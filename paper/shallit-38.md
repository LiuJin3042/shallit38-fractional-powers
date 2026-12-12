# Pattern Characterisations of Fractional Powers

### A complete answer to Shallit's Problem 38, with a Lean 4 formalisation

**Version 1.0 · 12 December 2026 · Unrefereed research release**

> **Status.** This is a research release, not a peer-reviewed publication. The main results are
> formalised and kernel-checked in Lean 4 / Mathlib; an independent verification of the mathematics
> and the formalisation is included in the repository (`verification/`). A Chinese version of the
> proof is available at [shallit-38-zh.md](shallit-38-zh.md).

> A friendly, illustrated introduction with no assumed background is in
> [`../guide/README.md`](../guide/README.md) (Chinese: [`../guide/zh.md`](../guide/zh.md)).

## Abstract

We settle Shallit's Problem 38 from the Oberwolfach Reports. For every non-integer real
$\alpha>1$ and every alphabet size $s$, we determine exactly when the set of words containing an
occurrence of an $\alpha$-power can be characterised by a set of word patterns under non-erasing
morphisms. If a single pattern set must work for words over *all* finite alphabets, the answer is
**no** for every non-integer $\alpha>1$. For a fixed finite alphabet of $s$ letters the answer is
**yes** if and only if $s=1$, or $s=2$ and $1<\alpha<2$, or $s\ge 3$ and $\alpha\le 1+\frac1s$ (the
threshold included); explicit pattern sets are given in Table 1. Infinite alphabets behave like the
universal reading and the empty alphabet is trivial. Where a pattern set exists, at most two
non-empty patterns always suffice; where it does not, no set of patterns — even an infinite one,
over an arbitrary variable alphabet — helps.

The fixed-alphabet classification for $s\ge 3$ was previously known outside the window
$2-2^{-16}<\alpha<2$, which was explicitly left open. We close the window with a new infinite
construction, based on Leech's 13-uniform substitution together with a non-uniform substitution
whose third image has length 31, which covers the whole range $2-\frac1{27}<\alpha<2$. Every case is
proved from the definitions, including the elementary small-exponent cases, the binary
counterexamples for non-integer $\alpha>2$, and both readings of the alphabet quantifier.

All results are formalised in Lean 4 / Mathlib, from the definitions, and checked by the Lean kernel
and by the independent kernel implementation Nanoda; the development includes a formal proof that
the formal definition is equivalent to the original $y^ey'$ definition of an $\alpha$-power. The
repository also contains five independent verification reports: an independent re-derivation of
every section, about 1,037,000 exact-arithmetic assertions on the finite and infinite constructions,
a hash-level audit of the toolchain and of the archived kernel export, and a literature search. No
fatal error or gap was found.

**Keywords:** combinatorics on words · fractional powers · pattern avoidance · non-erasing
morphisms · Shallit's Problem 38 · Lean 4 · formal verification

## Contents

1. Introduction
2. Preliminaries
3. The gap-lifting construction ($s\ge3$, $1<\alpha<2$)
4. Non-integer $\alpha>2$: binary counterexamples
5. Small alphabets
6. Universal, infinite and empty alphabets
7. Formal verification
8. Discussion: provenance, priority and open questions
References


## 1. Introduction

### 1.1 Patterns, powers and the question

A *pattern* is a non-empty word $P$ over an alphabet $\Delta$ of variables, and a word $w$ over an alphabet $\Sigma$ *matches* $P$ if $w=h(P)$ for some **non-erasing** morphism $h\colon\Delta^{*}\to\Sigma^{*}$, that is, $h(a)\neq\varepsilon$ for every variable $a$. Patterns express regularity in a deliberately uniform way: the pattern $XX$ describes the squares $uu$, the pattern $XXX$ describes the cubes, and the pair $\{XXX,XYXYX\}$ describes the words containing an overlap $axaxa$ (with $a$ a letter and $x$ a possibly empty word). This last example is Shallit's own illustration of a property captured by a *set* of patterns [1, p. 2231]. In general, a set $\mathcal{P}$ of patterns, finite or infinite, *characterises* a class $C$ of words over $\Sigma$ if, for every finite word $x\in\Sigma^{*}$, one has $x\in C$ exactly when some factor of $x$ matches some pattern in $\mathcal{P}$.

The classes of interest here come from the theory of repetitions. For integers $p>q\ge 1$, a word $w$ is an *exact $p/q$-power* if $w=y^{e}t$ for some integer $e\ge 1$, where $|y|=q$, $|w|=p$ and $t$ is a prefix of $y$ (possibly empty). A word $x$ *contains an occurrence of an $\alpha$-power* if some factor of $x$ is an exact $p/q$-power with $p/q\ge\alpha$. Thus $\alpha=2$ recovers squares and $\alpha=3$ cubes, while an overlap $axaxa$ is the exact $(2|x|+3)/(|x|+1)$-power $(ax)^{2}a$. The avoidability of such powers is a classical subject: Thue [4, 5] constructed infinite overlap-free binary words and infinite square-free ternary words, and Dejean [9] determined the repetition threshold of the ternary alphabet, namely $7/4$. We refer to Berstel's translation [6] for the original papers of Thue and for their context.

Shallit's question reverses the usual direction of avoidability theory. Rather than asking which powers can be avoided, it asks whether the property "contains an $\alpha$-power" can itself be recognised by a fixed family of patterns, in the same way that overlaps are recognised by the two patterns $XXX$ and $XYXYX$. For integer $\alpha=m$ the answer is trivially yes: the single pattern $X^{m}$ characterises the words containing an $m$-power. The interesting case is that of a non-integer $\alpha>1$.

### 1.2 Shallit's problem

Problem 38 of the Oberwolfach Report 37/2010 reads as follows [1, p. 2231]:

> **Problem 38.** Let $\alpha>1$ be a real number that is not an integer. Is there any set of patterns $P$, finite or infinite, such that $x$ has an occurrence of an $\alpha$-power iff some factor of $x$ matches some pattern $p\in P$?

The problem is followed by a remark in the same report:

> **Remark.** After my talk both James Currie and Julien Cassaigne suggested ways to show this is not possible, at least for some restricted ranges of $\alpha$. But some further work is still needed to cover all $\alpha>1$.

Several features of the statement are worth emphasising, because the answer depends on how they are read.

1. **The exponent is non-integral but otherwise arbitrary.** The quantifier is over all real $\alpha>1$ that are not integers; in particular $\alpha>2$ is in scope. The restriction to non-integers is natural, since $X^{m}$ settles the integer case.
2. **The pattern set may be infinite.** The problem asks for a set $P$ "finite or infinite"; accordingly, a negative answer must defeat every set of patterns, not merely every finite one.
3. **Matching is non-erasing.** Patterns are non-empty words, and the morphisms used to match them map every variable to a non-empty word. This is the convention of the report [1, p. 2230].
4. **One asks only for a factor match.** The word $x$ need not itself be a power; it suffices that one of its factors matches a pattern of $P$.
5. **The alphabet is not explicitly quantified.** The report introduces an alphabet $\Sigma$ as "a nonempty, finite set of symbols" [1, p. 2230], but Problem 38 does not say whether the same set $P$ must work for words over every finite alphabet, or whether the alphabet is fixed in advance and $P$ may depend on it. The two readings genuinely differ, and both are answered below.

Following Ferudun [2, §1.1], we call the first reading the *universal reading* $(U)$: a single set $P$ must characterise the $\alpha$-powers for words over every finite alphabet, as the patterns $XXX$ and $XYXYX$ do for overlaps. In the second, *fixed-alphabet* reading $(F_s)$, an alphabet $\Sigma$ of $s$ letters is fixed in advance and $P$ may depend on $\Sigma$; the equivalence is then required only for words $x\in\Sigma^{*}$. A positive answer in $(U)$ gives a positive answer in every $(F_s)$, while a negative answer in some $(F_s)$ gives a negative answer in $(U)$; it is therefore not a priori clear which reading the problem intends, and we treat both.

### 1.3 Prior work and the open window

The remark quoted above shows that Currie and Cassaigne already saw, at the time of the workshop, how to obtain negative answers "for some restricted ranges of $\alpha$". We have found no detailed write-up of their suggestions, and we are not aware of a systematic treatment of the general problem in the earlier literature: the question is of a different nature from the extensive literature on avoiding powers, and the methods of that literature do not directly supply the uniform pattern sets that Problem 38 asks for.

The situation changed in 2026 with the preprint of Ferudun [2], which is unrefereed and whose proofs are not assumed here. Its results are as follows.

* **Universal reading.** For every non-integer $\alpha>1$ there is no set of patterns that works for words over all finite alphabets [2, Theorem 1.2]. The argument is short and elementary: one inflates a letter of a suitable periodic word into a block of many new letters, so that the alphabet size grows as $\alpha$ approaches an integer. The author states that the argument may be folklore or may coincide with the ideas of Currie and Cassaigne, and claims no priority for it [2, §1.3, §7].
* **Fixed alphabets.** For an alphabet of $s$ letters and a non-integer $\alpha>1$, a characterising pattern set exists for every $\alpha$ when $s=1$; exists if and only if $\alpha<2$ when $s=2$; and exists if and only if $\alpha\le 1+1/s$ when $s\ge 3$, *except* for the window
$$2-2^{-16}<\alpha<2,$$
which the preprint explicitly leaves open [2, Theorem 1.3 and Table 1]. The positive direction is witnessed by the two patterns $XX,XYX$ (by $XX$ alone for two-letter alphabets when $3/2<\alpha<2$, and by $X^{\lceil\alpha\rceil}$ for a one-letter alphabet). For $1<\alpha<2$, the negative direction outside the window is obtained from an infinite family of explicit certificates; $29$ of them, computed exactly, cover $5/3<\alpha\le 2-2^{-16}$, and two further certificates cover $(4/3,7/4]$ [2, Proposition 6.1]. The window remains because the family of certificates is infinite while only finitely many members have been computed; Remark 6.2 of [2] reduces the closing of the window to an unproved statement about factors of words derived from the Thue–Morse word, and states explicitly that the author has no proof of it.

Thus, before the present work, the fixed-alphabet classification was complete except for the single interval $2-2^{-16}<\alpha<2$ with $s\ge 3$. That interval is small — $2-2^{-16}=2-1/65536\approx 1.9999847$ — but it is precisely the region in which an unbounded family of better and better certificates is needed: no finite computation can reach the exponent $2$, and an infinite construction is required. The preprint [2] also gives the answers for $s=1$ and $s=2$ and the universal reading, and all of these are re-proved from the definitions in the present paper.

### 1.4 The main theorem

Throughout, $\alpha>1$ is a real number that is not an integer, $s\ge 1$ is the size of a fixed finite alphabet, and $H_\alpha$ denotes the set of finite words containing an occurrence of an $\alpha$-power (Section 2 makes the definitions precise). Define the predicate
$$
\operatorname{Allowed}(s,\alpha)
\;\iff\;
s=1\ \ \lor\ \ (s=2\ \land\ \alpha<2)\ \ \lor\ \ (s\ge 3\ \land\ \alpha\le 1+\tfrac1s).
$$

**Theorem 1.1** (Main theorem). *Let $\alpha>1$ be a non-integer real number.*

1. *For every integer $s\ge 1$, over a fixed alphabet $\Sigma$ of $s$ letters there exists a set $\mathcal{P}$ of patterns characterising $H_\alpha$ over $\Sigma$ if and only if $\operatorname{Allowed}(s,\alpha)$ holds.*
2. *No set of patterns characterises $H_\alpha$ simultaneously for the words over all finite alphabets (the universal reading).*
3. *There is no such set over any infinite alphabet; over the empty alphabet the empty set of patterns works.*

*Moreover, in the positive cases the following explicit finite pattern sets work:*
$$
\begin{array}{ll}
s=1: & \{X^{\lceil\alpha\rceil}\},\\[2pt]
s=2,\ \alpha\le 3/2: & \{XX,XYX\},\qquad
s=2,\ 3/2<\alpha<2:\ \{XX\},\\[2pt]
s\ge 3,\ \alpha\le 1+1/s: & \{XX,XYX\}.
\end{array}
$$
*In the negative cases no set of patterns whatsoever works, even if the variable alphabet is infinite, the pattern set is infinite, and empty patterns are permitted.*

The fixed-alphabet part of the theorem is summarised in Table 1, and the remaining alphabet readings in Table 2.

**Table 1.** The existence of a characterising pattern set over a fixed finite alphabet of size $s$, for a non-integer $\alpha>1$.

| Alphabet size | A characterising pattern set exists | Explicit set in the positive case |
|---|---|---|
| $s=1$ | yes, for every non-integer $\alpha>1$ | $\{X^{\lceil\alpha\rceil}\}$ |
| $s=2$ | if and only if $1<\alpha<2$ | $\{XX,XYX\}$ for $\alpha\le 3/2$; $\{XX\}$ for $3/2<\alpha<2$ |
| $s\ge 3$ | if and only if $\alpha\le 1+\frac1s$ | $\{XX,XYX\}$ |

**Table 2.** The other readings of the alphabet quantifier, for a non-integer $\alpha>1$.

| Quantification over the alphabet | A characterising pattern set exists |
|---|---|
| one set for all finite alphabets (reading $(U)$) | no, for every non-integer $\alpha>1$ |
| a fixed infinite alphabet | no, for every non-integer $\alpha>1$ |
| the empty alphabet | yes (the empty pattern set) |

Two remarks on the statement are in order. First, whenever $\operatorname{Allowed}(s,\alpha)$ holds, the positive witness is a set of at most two non-empty patterns; in particular the infinite allowance of the problem is never needed on the positive side. Second, in the negative cases the non-existence holds in the strongest possible form: over a fixed alphabet $\Sigma$ no set of patterns works, and this conclusion is insensitive to the size of the variable alphabet and to the cardinality of the pattern set. The equality case $\alpha=1+1/s$ lies on the positive side of the threshold.

### 1.5 What is new, and what is not

We state the position of this work relative to [2] plainly.

*Results already contained in the unrefereed preprint [2].* The universal reading is answered negatively in [2, Theorem 1.2], by an argument that is elementary and possibly folklore. The fixed-alphabet classification outside the window $2-2^{-16}<\alpha<2$, including the cases $s=1$ and $s=2$ and the negative answers for non-integer $\alpha>2$, is also contained in [2, Theorem 1.3]. None of these results is claimed as new here.

*The new mathematical contribution of this paper.* The window $2-2^{-16}<\alpha<2$ is closed by an infinite construction (Section 3). It is built from Leech's classical $13$-uniform substitution $L$ [3, 7], whose fixed point is square-free (indeed its critical exponent is $15/8$ [8]), together with a non-uniform substitution $F$ that agrees with $L$ on two letters and whose third image has length $31$. A quantitative "gap" condition $G_K$ on a word $U$ controls every repetition in $U^2$ except the copy of $U$ onto itself; a lifting lemma shows that $G_{11}$ propagates through $L$ and that $G_{27}$ propagates through $F$; and a length lemma produces, for every length scale $n$, a suitable word $U$ of length between $n$ and $3n/2$. The resulting certificates cover the whole interval $2-1/27<\alpha<2$, which contains the window $(2-2^{-16},2)$. Together with the finite certificates bridging $(4/3,63/32]$ (adapted from [2, Proposition 6.1] and re-verified here) and elementary arguments for the remaining ranges, this completes the proof of Theorem 1.1.

*The remaining contributions.* These are expository and computational rather than claims of new theorems: complete proofs from the definitions of all cases of Theorem 1.1, including the small alphabets and the non-integer exponents $\alpha>2$; a Lean 4 formalisation of every result, from the definitions, with a formal proof that the formal definition of an $\alpha$-power occurrence is equivalent to the original $y^{e}t$ definition; and an independent verification of the mathematics, the formalisation and the data by five independent verifiers.

*What we do not claim.* We do not claim the first solution of the whole of Problem 38. The universal reading was already answered in [2] (and the argument there may be folklore, and was anticipated in spirit by the remarks of Currie and Cassaigne recorded by Shallit). The fixed-alphabet classification outside the window was already obtained in [2]. The new contribution is the window proof, the complete proof of all cases from the definitions, the formalisation and the independent re-certification. Section 8 discusses the provenance and the limits of the priority claim in detail.

### 1.6 Overview of the proof

The proof of Theorem 1.1 is split into three parts.

**Part I: the window, $s\ge 3$ and $1<\alpha<2$ (Section 3).** By the closure lemma of Section 2, to show that no pattern set exists it suffices to exhibit a word $x$ and a non-erasing morphism $\sigma$ with $\operatorname{ce}(x)\ge\alpha>\operatorname{ce}(\sigma(x))$: a pattern set characterising $H_\alpha$ would force $\sigma(x)\in H_\alpha$. Section 3 constructs such certificates for every $\alpha\in(2-1/27,2)$. The construction is built on the gap condition $G_K(U)$ for the square $U^2$, on the two substitutions $L$ and $F$, and on the lifting lemma $G_{11}(U)\Rightarrow G_{11}(L(U))$ and $G_{11}(U)\Rightarrow G_{27}(F(U))$; its two finite inputs, a decoding property of $11$-letter windows and the absence of short squares in the images, are verified by exhaustive finite computation. Seeds and a strong induction on length then provide, for every $n\ge 2$, a suitable word $U$ with $n<|U|\le 3n/2$, and for $n\ge 26$ such a word of the form $U=L(V)$. Writing $U=W2$ and $x=W2W$, the word $x$ has exponent $2-1/|U|>\alpha$, while the image under $F$ is $F(U)^{2}$ with the final $31$ letters deleted; any period equal to $|F(U)|$ gives exponent at most $2-31/|F(U)|<\alpha$, and every other period is controlled by $G_{27}$. The remaining ranges are covered by Ferudun's finite certificates bridging $(4/3,63/32]$ (re-derived and verified here) and by elementary arguments on $(1+1/s,4/3]$, while the positive direction for $\alpha\le 1+1/s$ uses the two patterns $XX,XYX$ and a pigeonhole argument.

**Part II: non-integer $\alpha>2$ (Section 4).** For $\alpha>2$ no pattern set exists over an alphabet with at least two letters. The proof constructs, for each non-integer $\alpha>2$, a binary word $x=u^{k}v$ and a non-erasing binary morphism $f$ with $\operatorname{ce}(x)\ge\alpha>\operatorname{ce}(f(x))$, using a periodic-sequence construction with two substitutions $\mu$ and $\sigma$, a lifting lemma for a counting condition $C_c$, and a length lemma; three cases cover all $\beta=\alpha-\lfloor\alpha\rfloor\in(0,1)$. This part adapts ideas of [2, §§4–5] and is self-contained.

**Part III: small and other alphabets (Sections 5–6).** The case $s=1$ is settled by the pattern $X^{\lceil\alpha\rceil}$, and $s=2$ by the patterns $XX,XYX$ for $\alpha\le 3/2$ and $XX$ for $3/2<\alpha<2$, with the negative direction for $\alpha>2$ imported from Part II. The universal reading follows from the fixed-alphabet classification: for any given non-integer $\alpha>1$ one chooses an alphabet size that is negative for $\alpha$ (a large $s$ when $\alpha<2$, two letters when $\alpha>2$). Infinite alphabets reduce to finite ones by restriction, and the empty alphabet is trivial.

The paper is organised accordingly: Section 2 fixes notation and proves the preliminary lemmas, Section 3 treats the window and completes the classification for $s\ge 3$ and $1<\alpha<2$, Section 4 covers non-integer $\alpha>2$, Section 5 the small alphabets, Section 6 the remaining readings, Section 7 the formal verification, and Section 8 the discussion of provenance, priority and open questions.

### 1.7 How this paper is verified

All results of the paper have been formalised in Lean 4 [10] on top of Mathlib [11], from the definitions, in the single file `formalization/Complete.lean`. The formalisation includes a direct formalisation of the original $y^{e}t$ definition of an $\alpha$-power occurrence and a proof that it is equivalent to the period/slice definition used in the paper (`SourceAudit.bridge`), so the formal theorem is stated in the language of the original problem. The main formal statements are `Circular.fixed` and `Circular.fixed_no` for the fixed-alphabet classification, and `Circular.universal`, `Circular.infinite_no`, `Circular.empty_yes` for the other readings. The development contains no `sorry`, custom axiom, `native_decide`, `opaque` declaration or `unsafe` code; it is elaborated with warnings treated as errors; the $16$ axiom-dependency reports for the main statements are all exactly $[\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}]$; and the exported proof is replayed by two independent kernels, Lean's `leanchecker` and the separate Rust checker Nanoda (10,002 declarations, no errors). Four corruption controls confirm that the kernel-reduced finite certificates are load-bearing, and a fresh export reproduces the archived proof export byte for byte.

Independently of the authors, five verification workstreams (four mathematical/formal and one literature audit) re-derived the arguments and the finite data from scratch; they report about $1{,}037{,}000$ exact-arithmetic assertions with zero failures, an audit of the Lean statements against the paper, a hash-level audit of the toolchain and of the archived kernel export, and a search of the literature. No fatal error or gap was found. Section 7 describes the formalisation and the checking pipeline in detail, and the repository directory `verification/` contains the full reports of the five verifiers.

## 2. Preliminaries

This section fixes notation and records the elementary facts used throughout. All words are finite words over a finite, non-empty alphabet unless stated otherwise.

### 2.1 Words and factors

Let $\Sigma$ be an alphabet and $\Sigma^{*}$ the free monoid of words over $\Sigma$, with empty word $\varepsilon$ and concatenation written multiplicatively. For a word $w$, the *length* is $|w|$, the *letter at position $i$* is $w_{i}$ (positions are numbered from $0$), and for integers $0\le i\le j\le|w|$ the *factor*
$$
w[i,j)=w_{i}w_{i+1}\cdots w_{j-1}
$$
is the contiguous block of letters from position $i$ up to but excluding position $j$; it is empty when $i=j$. A factor of $w$ is a word of the form $w[i,j)$. A *prefix* is a factor $w[0,j)$ and a *suffix* is a factor $w[i,|w|)$. Powers are written $w^{0}=\varepsilon$ and $w^{e}=ww^{e-1}$ for $e\ge 1$.

### 2.2 Periods

Let $w$ be a non-empty word. An integer $p\ge 1$ is a *period* of $w$ if
$$
w_{i}=w_{i+p}\qquad\text{for all }0\le i<|w|-p.
$$
(By convention the condition is vacuous when $p\ge|w|$, so every such $p$ is a period; the least period of a non-empty word is at most $|w|$.) Equivalently, using the factor notation, $p$ is a period of $w$ if and only if
$$
w[i,i+\ell)=w[i+p,i+p+\ell)
\qquad\text{whenever }0\le i,\ \ell\ge 0,\ i+p+\ell\le|w|.
$$
Indeed, taking $\ell=1$ recovers the first definition, and conversely, if $w_{i}=w_{i+p}$ holds for all admissible $i$, then the two blocks of the second display agree position by position. The least period of a non-empty word $w$ is denoted $\operatorname{per}(w)$.

### 2.3 Exponents and the class $H_\alpha$

Let $w$ be a non-empty word. A non-empty factor $f$ of $w$ has *ratio* $|f|/\operatorname{per}(f)$, and the *maximum exponent* (or critical exponent) of $w$ is
$$
\operatorname{ce}(w)=\max\bigl\{\,|f|/\operatorname{per}(f)\;:\;f\ \text{a non-empty factor of }w\,\bigr\}.
$$
The maximum is attained because $w$ has finitely many factors, and $\operatorname{ce}(w)\ge 1$ because a single letter has ratio $1$. We extend the definition by $\operatorname{ce}(\varepsilon)=0$. For a real number $\alpha>1$ put
$$
H_\alpha=\{\,x\in\Sigma^{*}\;:\;\operatorname{ce}(x)\ge\alpha\,\}.
$$
Thus $H_\alpha$ consists of the words containing a factor whose period is small compared with its length; the words not in $H_\alpha$ are those that avoid $\alpha$-powers. We shall use the two descriptions interchangeably.

### 2.4 Exact powers and the equivalence lemma

We recall the definition from [1, p. 2231]. For integers $p>q\ge 1$, a word $w$ is an *exact $p/q$-power* if
$$
w=y^{e}t
$$
for some integer $e\ge 1$, where $|y|=q$, $|w|=p$, and $t$ is a prefix of $y$ (possibly empty; note that $t=y$ can be absorbed into $y^{e}$ and is therefore harmless). A word $x$ *contains an occurrence of an $\alpha$-power* if some factor of $x$ is an exact $p/q$-power for integers $p>q\ge 1$ with $p/q\ge\alpha$. The following lemma records that this original definition, the period description of $\alpha$-powers, and the maximum exponent coincide; it is the statement formalised as `SourceAudit.bridge`.

**Lemma 2.1.** *Let $\alpha>1$ be a real number and let $x$ be a finite word. The following are equivalent:*

1. *$x$ contains an occurrence of an $\alpha$-power;*
2. *$\operatorname{ce}(x)\ge\alpha$;*
3. *there are integers $i\ge 0$ and $p,\ell\ge 1$ with $i+p+\ell\le|x|$ and*
$$
x[i,i+\ell)=x[i+p,i+p+\ell),\qquad p+\ell\ge\alpha p.
$$

*Proof.* $(1)\Rightarrow(3)$: suppose that $x$ contains a factor $f=x[i,i+P)$ that is an exact $P/Q$-power with $P/Q\ge\alpha$. Then $Q$ is a period of $f$, so $x[i,i+\ell)=x[i+Q,i+Q+\ell)$ for $\ell=P-Q\ge 1$, and $Q+\ell=P\ge\alpha Q$. This is (3) with the period $p=Q$.

$(3)\Rightarrow(1)$: let $i,p,\ell$ be as in (3) and let $f=x[i,i+p+\ell)$. Then $f$ has length $p+\ell$ and period $p$, and $p+\ell\ge\alpha p>p$ because $\alpha>1$. Put $q=\operatorname{per}(f)\le p$ and $e=\lfloor(p+\ell)/q\rfloor\ge 1$. Since $f$ has period $q$, we have $f=y^{e}t$ with $y=f[0,q)$ and $t=f[eq,p+\ell)$, and $t$ is a prefix of $y$. Thus $f$ is an exact $(p+\ell)/q$-power, and $(p+\ell)/q\ge(p+\ell)/p\ge\alpha$. This is (1).

$(2)\Leftrightarrow(3)$: if $\operatorname{ce}(x)\ge\alpha$, some non-empty factor $f$ has $|f|/\operatorname{per}(f)\ge\alpha$; taking $q=\operatorname{per}(f)$ and $p=|f|$ gives $p>q$, $\ell=p-q\ge 1$, and the slice condition with period $q$, so (3) holds. Conversely, given (3), the factor $f=x[i,i+p+\ell)$ has period $p$; hence $\operatorname{per}(f)\le p$ and $|f|/\operatorname{per}(f)\ge(p+\ell)/p\ge\alpha$, giving (2). $\square$

In the notation of Lemma 2.1, the parameter $p$ is a period of the matched factor and $\ell$ is the length of the match; the exponent of the factor is $(p+\ell)/p$. This is the form used in Sections 3–4.

### 2.5 Patterns and non-erasing matches

Let $\Delta$ be an alphabet of *variables*, disjoint from $\Sigma$. A *pattern* is a non-empty word $P$ over $\Delta$. A morphism $h\colon\Delta^{*}\to\Sigma^{*}$ is *non-erasing* if $h(a)\neq\varepsilon$ for every $a\in\Delta$, and a word $w\in\Sigma^{*}$ *matches* $P$ if $w=h(P)$ for some non-erasing morphism $h$. A *pattern set* is a subset $\mathcal{P}\subseteq\Delta^{*}$ of non-empty patterns, with a common variable alphabet $\Delta$ for all its members; a word $w$ matches $\mathcal{P}$ if it matches some $P\in\mathcal{P}$. Finally, $\mathcal{P}$ *characterises* a class $C\subseteq\Sigma^{*}$ if for every $x\in\Sigma^{*}$,
$$
x\in C\quad\Longleftrightarrow\quad\text{some factor of }x\text{ matches some }P\in\mathcal{P}.
$$
We write $XX$ for the pattern $X X$, $XYX$ for $X Y X$, and so on, where $X,Y$ are variables; and $X^{m}$ for the pattern consisting of $m$ copies of the variable $X$. Thus a word matches $XX$ exactly when it contains a square $uu$ with $u\neq\varepsilon$, and it matches $XYX$ exactly when it contains a factor $uvu$ with $u,v\neq\varepsilon$.

Two observations will be used repeatedly. First, a word matches $\{XX,XYX\}$ exactly when it contains two occurrences of the same letter: adjacent occurrences give a match of $XX$, and non-adjacent ones give a match of $XYX$ with the intermediate word as the image of $Y$. Second, the patterns $XXX$ and $XYXYX$ together characterise the words containing an overlap; this is Shallit's example [1, p. 2231] and the prototype of a pattern characterisation.

### 2.6 The closure lemma

The following criterion is the main tool for the negative direction. It is elementary and appears as Lemma 2.2 in [2]; we give a complete proof for convenience.

**Lemma 2.2** (closure lemma). *Let $\Sigma$ be a finite non-empty alphabet, let $\alpha>1$, and let $H_\alpha\subseteq\Sigma^{*}$ be as in Section 2.3. The following are equivalent:*

1. *there is a set of patterns characterising $H_\alpha$ over $\Sigma$;*
2. *$\sigma(H_\alpha)\subseteq H_\alpha$ for every non-erasing morphism $\sigma\colon\Sigma^{*}\to\Sigma^{*}$.*

*Proof.* $(1)\Rightarrow(2)$: let $\mathcal{P}$ characterise $H_\alpha$ over $\Sigma$, let $\sigma$ be non-erasing and let $x\in H_\alpha$. Then $x\in\Sigma^{*}$ contains a factor $h(P)$ with $P\in\mathcal{P}$ and $h\colon\Delta^{*}\to\Sigma^{*}$ non-erasing, say $x=u\,h(P)\,v$. Applying $\sigma$ gives
$$
\sigma(x)=\sigma(u)\,(\sigma\circ h)(P)\,\sigma(v),
$$
and $\sigma\circ h$ is non-erasing; hence $\sigma(x)$ matches $P\in\mathcal{P}$ and therefore $\sigma(x)\in H_\alpha$.

$(2)\Rightarrow(1)$: assume $H_\alpha$ is closed under non-erasing endomorphisms. Take $\mathcal{P}=H_\alpha$ itself, viewed as a set of patterns over a copy of $\Sigma$ (every non-empty word is a pattern in which each letter is a variable). A word $x\in H_\alpha$ matches itself via the identity morphism, which is non-erasing. Conversely, suppose that a factor $f$ of a word $x$ matches some $P\in\mathcal{P}$, say $f=h(P)$ with $h$ non-erasing; extend $h$ to a morphism $\sigma\colon\Sigma^{*}\to\Sigma^{*}$ by mapping every letter of $\Sigma$ not occurring in $P$ to itself. Then $\sigma$ is a non-erasing endomorphism and $\sigma(P)=f$, so $f\in H_\alpha$ by closure. Since $\operatorname{ce}(x)\ge\operatorname{ce}(f)\ge\alpha$, we have $x\in H_\alpha$. $\square$

**Corollary 2.3** (certificates). *Let $\Sigma$ be a finite alphabet, $\alpha>1$, and suppose that there exist a word $x\in\Sigma^{*}$ and a non-erasing morphism $\sigma\colon\Sigma^{*}\to\Sigma^{*}$ with*
$$
\operatorname{ce}(x)\ge\alpha>\operatorname{ce}(\sigma(x)).
$$
*Then no set of patterns characterises $H_\alpha$ over $\Sigma$. The same conclusion holds over every larger alphabet, and in the universal reading.*

*Proof.* If a characterising set existed, Lemma 2.2 would give $\sigma(x)\in H_\alpha$, that is, $\operatorname{ce}(\sigma(x))\ge\alpha$ by Lemma 2.1, contradicting the hypothesis. For a larger alphabet $\Sigma'\supseteq\Sigma$, extend $\sigma$ by the identity on $\Sigma'\setminus\Sigma$; the word $x$ and the extended morphism are then a certificate over $\Sigma'$. A set characterising the universal reading would in particular characterise $H_\alpha$ over $\Sigma$, so the universal reading is also impossible. $\square$

We call a pair $(x,\sigma)$ as in Corollary 2.3 a *certificate* for the interval $(\operatorname{ce}(\sigma(x)),\operatorname{ce}(x)]$: it rules out every $\alpha$ in that interval. This is exactly the form in which the negative results of Sections 3–4 are produced.

### 2.7 The threshold $1+1/s$

The threshold in Theorem 1.1 has an elementary explanation. Fix an alphabet $\Sigma$ of $s$ letters and let $1<\alpha\le 1+1/s$. Then a word $x\in\Sigma^{*}$ contains an $\alpha$-power if and only if some letter occurs at least twice in $x$. Indeed, if two positions $i<j$ carry the same letter, choose such a pair with minimal distance $d=j-i$. By minimality the letters $x_{i},x_{i+1},\dots,x_{j-1}$ are pairwise distinct, so $d\le s$; the factor $x[i,j+1)=x[i,i+d+1)$ has length $d+1$ and period $d$, hence exponent $(d+1)/d=1+1/d\ge 1+1/s\ge\alpha$, and Lemma 2.1 gives an $\alpha$-power. Conversely, if a factor is an exact $p/q$-power with $p>q$, then its positions $0$ and $q$ carry the same letter, so the factor has a repeated letter. Combining this with the observation of Section 2.5, the pattern set $\{XX,XYX\}$ characterises $H_\alpha$ over $\Sigma$ whenever $1<\alpha\le 1+1/s$. This is the positive half of the threshold for $s\ge 3$; the full classification is proved in Sections 3–6.

### 2.8 Notation

The notation used throughout the paper is collected in Table 3. Symbols introduced only in later sections are listed with a reference to their definition.

**Table 3.** Notation.

| Notation | Meaning |
|---|---|
| $\Sigma$, $s$ | finite alphabet and its size $s=\lvert\Sigma\rvert$ |
| $\Sigma^{*}$, $\varepsilon$ | free monoid of words, empty word |
| $\lvert w\rvert$, $w_{i}$, $w[i,j)$ | length, letter at position $i$, factor |
| $p$ | a period |
| $\operatorname{per}(w)$ | least period of a non-empty word $w$ |
| $\operatorname{ce}(w)$ | maximum exponent of a non-empty word $w$ |
| exact $p/q$-power | a word $y^{e}t$ with $\lvert y\rvert=q$, $\lvert y^{e}t\rvert=p$, $t$ a prefix of $y$ |
| $H_\alpha$ | words containing an occurrence of an $\alpha$-power |
| $\Delta$, $P$, $\mathcal{P}$ | variable alphabet, pattern, pattern set |
| $h$, non-erasing | morphism $h\colon\Delta^{*}\to\Sigma^{*}$ with $h(a)\neq\varepsilon$ |
| $\operatorname{Allowed}(s,\alpha)$ | existence predicate of Theorem 1.1 |
| $G_{K}(U)$ | gap condition on $U^{2}$ (Section 3.1) |
| $L$, $F$ | the $13$-uniform Leech substitution and the companion substitution (Section 3.1) |
| $\mu$, $\sigma$, $C_{c}$ | binary substitutions and counting condition (Section 4.2) |

For a morphism $\sigma$ on $\Sigma^{*}$ and a set $H\subseteq\Sigma^{*}$ we write $\sigma(H)=\{\sigma(x):x\in H\}$; and for a fixed non-integer $\alpha>1$ the symbol $s$ always denotes the size of the fixed alphabet under consideration.


## 3. The gap-lifting construction

In this section we prove the negative half of the classification for $1<\alpha<2$ on alphabets with at least three letters, and we also prove the positive half; together these give the sharp threshold $\alpha\le 1+1/s$ for $s\ge3$. The main new idea is a way of building a word whose square $U^2$ has exactly one high-exponent repetition — the copy of $U$ onto itself — and then destroying that repetition by a morphism, while keeping every other repetition short. The two gap constants that drive the construction are $11$ and $27$.

Throughout, words are finite sequences of letters. Positions are numbered from $0$, $x[i,j)$ denotes the factor $x_ix_{i+1}\cdots x_{j-1}$, and $x^2=xx$. We write $H_\alpha$ for the set of finite words containing an $\alpha$-power occurrence in the sense of Section 2 (Lemma 2.1): $x\in H_\alpha$ if and only if there are integers $i\ge0$, $p,\ell\ge1$ with
$$i+p+\ell\le |x|,\qquad x[i,i+\ell)=x[i+p,i+p+\ell),\qquad p+\ell\ge \alpha p.$$
By Corollary 2.3 — the certificate form of the closure lemma of Section 2.6 — it is enough to exhibit, for each $\alpha$ in the relevant range, a word $x\in H_\alpha$ and a non-erasing morphism $f$ with $f(x)\notin H_\alpha$: if a set of patterns characterised $H_\alpha$ over $\Sigma$, the closure lemma would force $f(x)\in H_\alpha$, a contradiction. No finiteness assumption on the pattern set is used. The section is organised as follows. Sections 3.1 and 3.2 introduce the two ingredients: a quantitative *gap condition* $G_K$ that forbids all long repetitions in $U^2$ except the copy at distance $|U|$, and two finite facts about the images of two specific morphisms $L$ and $F$. Section 3.3 shows that the gap condition is *lifted* through $L$ and $F$, with constants $11$ and $27$. Section 3.4 supplies, for every length scale $n$, a word $U=L(V)$ of length between $n$ and $3n/2$ whose square satisfies the gap condition. Section 3.5 turns this into certificates for the whole window $(2-1/27,2)$: the word $x=W2W$ has exponent $2-1/|W2|$, while its image under $F$ has lost its one high-exponent repetition. Section 3.6 records Ferudun's finite certificates, which bridge $(4/3,63/32]$, and Section 3.7 assembles the sharp threshold: the positive direction via the two patterns $XX,XYX$ and the complete negative direction.

### 3.1 The gap condition $G_K$ and two morphisms

Our counterexample will be built from a word $U$ and its square $U^2=UU$. Write $N=|U|$. The square $U^2$ always has a very long repetition: the two copies of $U$ are equal, so at distance $N$ the match has length $N$ and exponent $2$. This repetition is going to be destroyed at the very end of the construction by deleting the last letter of the second copy. What we must control is every *other* repetition in $U^2$. Since any two equal factors of $U^2$ starting at positions $i<j$ witness a repetition of period $d=j-i$ and exponent $(d+\ell)/d$, where $\ell$ is the length of the equal factors, it is enough to bound the lengths of all such equal factors whose distance is not $N$. This is the content of the next definition.

**Definition 3.1 (gap condition).** Let $K\ge1$ be an integer and let $U$ be a non-empty word with $N=|U|$. We say that $U$ satisfies $G_K$, written $G_K(U)$, if for all integers $0\le i<j$ and all $\ell\ge0$ such that $j+\ell\le 2N$ and
$$U^2[i,i+\ell)=U^2[j,j+\ell),$$
the following implication holds:
$$d:=j-i\ne N\quad\Longrightarrow\quad K\ell\le (K-1)d. \qquad(3.1)$$

The integer $\ell$ is allowed to be $0$, in which case the condition is vacuous. For $d\ne N$ the inequality (3.1) is equivalent to
$$\frac{d+\ell}{d}\le 1+\frac{K-1}{K}=2-\frac{1}{K}.$$
Consequently $G_K(U)$ says precisely that **every repetition in $U^2$ whose period is different from $N$ has exponent at most $2-1/K$**; the quantity $d-\ell$ is the "gap" of the match, and (3.1) says that the gap is at least $d/K$, which motivates the name. The condition is a statement about all pairs of equal factors of $U^2$, including overlapping ones; however, for $d\ne N$ it automatically excludes overlaps: since $d>0$, (3.1) gives $K\ell\le(K-1)d<Kd$, hence $\ell<d$. The distance $N$ is deliberately exempt, because the pair $(i,i+N)$ contains the two equal copies of $U$ and has exponent $2$; imposing (3.1) at distance $N$ would make $G_K$ unsatisfiable for every $U$ with $N\ge1$.

In the formal development $G_K$ is stated in the natural-number form $d\le K\cdot\max(d-\ell,0)$; this is equivalent to (3.1) for all $\ell\ge0$, because if $\ell\ge d$ both statements are false when $d>0$. One important consequence is the following.

**Lemma 3.2 (adjacent letters).** Let $U$ be a word with $N=|U|\ge2$ and $G_{11}(U)$. Then no two adjacent letters of $U^2$ are equal.

*Proof.* If $U^2[t]=U^2[t+1]$ then the two length-$1$ factors starting at $t$ and $t+1$ are equal, with distance $d=1\ne N$ and length $\ell=1$. The inequality (3.1) for $K=11$ would give $11\le10$, a contradiction. $\square$

In particular, under the hypotheses of Lemma 3.2, the word $U^2$ has no two adjacent equal letters; we shall use this in Section 3.2, where the two local facts require an adjacent-distinct source word.

Now we introduce the two morphisms. The first, denoted $L$, is Leech's $13$-uniform substitution [3]; the second, denoted $F$, agrees with $L$ on $0$ and $1$ and replaces the image of $2$ by a word of length $31$. Both are given by the following table, in which the entries are words over $\{0,1,2\}$.

| $a$ | $L(a)$ | $F(a)$ |
|:---:|---|---|
| $0$ | `0121021201210` | `0121021201210` |
| $1$ | `1202102012021` | `1202102012021` |
| $2$ | `2010210120102` | `2010210120212012102120210120102` |

For a word $w=w_0w_1\cdots w_{m-1}$ we write $B(w)=B(w_0)B(w_1)\cdots B(w_{m-1})$ for $B\in\{L,F\}$, so that $L$ and $F$ are non-erasing morphisms. The following properties are read directly from the table (only the entry for $a=2$ needs counting):

1. every image begins with its source letter: $L(a)$ and $F(a)$ start with $a$;
2. $L$ is $13$-uniform, that is, $|L(a)|=13$ for all three letters, and $L(2)$ ends with $2$;
3. the images of $F$ have lengths $13,13,31$, and a direct count gives
$$|F(L(0))|=241,\qquad |F(L(1))|=259,\qquad |F(L(2))|=241,$$
where $F(L(a))$ denotes the image under $F$ of the $13$-letter word $L(a)$.

From (2) and (3) we obtain, for every word $V$,
$$|L(V)|=13|V|\qquad\text{and}\qquad |F(L(V))|\le 260|V|=20|L(V)|. \qquad(3.2)$$
The first identity is immediate. For the second, $F(L(V))=F(L(V_0))\cdots F(L(V_{m-1}))$, and each factor has length at most $259$, so $|F(L(V))|\le259|V|\le260|V|$. The inequality (3.2) is the reason for the particular shape of $F$: in the final argument a single letter $2$ is deleted from the second copy of $U$, and its image $F(2)$ has length $31$, whereas on average a letter of a word of the form $L(V)$ expands under $F$ to at most $20$ letters. This discrepancy is what lowers the exponent of the surviving long repetition below $\alpha$.

### 3.2 Two local facts about the images of $L$ and $F$

We now record two finite facts, both about the images of a word with no two adjacent equal letters. Fix $B\in\{L,F\}$. For a word $w=w_0w_1\cdots w_{m-1}$, every position of $B(w)$ lies in exactly one block $B(w_k)$; if it lies in block $B(w_k)$ at offset $r$, then $0\le r<|B(w_k)|$.

**Lemma 3.3 (local decoding).** Let $w$ be a word with no two adjacent equal letters, and let $B\in\{L,F\}$. Suppose that a position $h$ of $B(w)$ is followed by at least $11$ letters. Then the factor of length $11$ beginning at $h$ determines the source letter and the offset: whenever such a factor is equal to the length-$11$ factor beginning at a position $h'$ of $B(w')$ for another adjacent-distinct word $w'$, the corresponding pairs $(a,r)$ and $(a',r')$ coincide.

**Lemma 3.4 (no short squares).** Let $w$ be a word with no two adjacent equal letters. For $B\in\{L,F\}$ and every $1\le d\le10$ and every position $h$ with $h+2d\le|B(w)|$, the two length-$d$ factors of $B(w)$ starting at $h$ and at $h+d$ are different.

Thus in the images under $L$ or $F$ of an adjacent-distinct word there are no squares of period $1,\dots,10$, and every long enough window carries the address of its source position. Both assertions are finite and are proved simultaneously by the following exhaustive check. The key observation is that a factor of length at most $20$ starting anywhere in $B(w)$ meets at most three consecutive blocks. Indeed, if it starts at offset $r$ in a block $B(a)$, at least one letter of that block remains, and the next block contributes at least $13$ letters, so at least $14$ letters are available from the first two blocks; only the last six letters of a length-$20$ factor can require the third block. A window of length $11$ is even simpler: at most two blocks are needed. If the source word ends before two more blocks are available, we append one or two letters to it, maintaining the property that adjacent letters are distinct; this is always possible over $\{0,1,2\}$, and it does not change any factor of the original image, because the image of the extended word has the image of the original word as a prefix. Hence every window or square that occurs in the image of an adjacent-distinct word occurs with the same source letter and offset in the image of a three-letter word $abc$ with $a\ne b$ and $b\ne c$.

This reduces both lemmas to the following finite computation. For each of the two morphisms $B=L,F$, initialise an empty dictionary $D$, and for every triple $(a,b,c)\in\{0,1,2\}^3$ with $a\ne b$ and $b\ne c$, and every $r=0,1,\dots,|B(a)|-1$, do the following. Put $v=B(a)B(b)B(c)[r,|B(a)|+|B(b)|+|B(c)|)$, the suffix of $B(a)B(b)B(c)$ beginning at offset $r$ of the first block; then $|v|\ge1+13+13=27\ge20$, so all positions needed below exist. Let $t=v[0,11)$ be the first $11$ letters of $v$. If $t$ is already a key of $D$, check that $D[t]=(a,r)$; otherwise set $D[t]:=(a,r)$. This verifies Lemma 3.3. Then, for $d=1,2,\dots,10$, check that $v[0,d)\ne v[d,2d)$; this verifies Lemma 3.4.

The outcome of this enumeration is the following table, where "starts" is the number of pairs $(a,b,c,r)$ examined and "keys" is the number of distinct length-$11$ factors found.

| $B$ | block lengths | starts | distinct keys | collisions | short squares |
|:---:|---|---:|---:|---:|---:|
| $L$ | $13,13,13$ | $156$ | $69$ | $0$ | $0$ |
| $F$ | $13,13,31$ | $228$ | $87$ | $0$ | $0$ |

The counts are easily checked: for $L$ there are $3\cdot2\cdot2=12$ triples and $13$ offsets each, giving $156$; for $F$ the triples with $a\in\{0,1\}$ contribute $8\cdot13=104$ starts, and those with $a=2$ contribute $4\cdot31=124$ starts, giving $228$. The enumeration is short enough to be reproduced by hand or by machine, and it has been checked both by an independent brute-force program and inside the proof assistant (`local_ok`, `context3`, `localInfo`); see Section 7 for details. In the rest of this section we use only the two conclusions of Lemmas 3.3 and 3.4.

### 3.3 The lifting lemma

We now show that the gap condition survives the application of $L$ and $F$: the constant $11$ is preserved by $L$, and becomes $27$ under $F$. This is the technical heart of the construction.

**Lemma 3.5 (lifting).** Let $U$ be a word with $|U|\ge2$ and $G_{11}(U)$. Then $G_{11}(L(U))$ and $G_{27}(F(U))$ both hold.

*Proof.* Write $B=L$ or $F$, let $M=13$ or $31$ be the maximal length of an image $B(a)$, and let $K'=11$ or $27$ be the target constant. Put $S=U^2$, so that $B(U)^2=B(S)$. Let $p<q$ be positions in $B(S)$, let $\ell\ge0$ be such that the two length-$\ell$ factors of $B(S)$ beginning at $p$ and $q$ are equal, and put $d=q-p$. We must show $K'\ell\le(K'-1)d$, assuming $d\ne|B(U)|$.

By Lemma 3.2 the word $S=U^2$ has no two adjacent equal letters. We distinguish two cases.

*Case 1: $\ell<11$.* If $d\le\ell$, then $d\le10$, and the equal factors of length $\ell\ge d$ at distance $d$ contain two adjacent equal blocks of length $d$: the first $d$ letters of the two factors are equal, so $B(S)[p,p+d)=B(S)[p+d,p+2d)$. This is a square of period $d\le10$ in $B(S)$, contradicting Lemma 3.4 applied to the adjacent-distinct word $S$. Hence $d>\ell$. Since $\ell\le10$ and $d-\ell\ge1$, we have $\ell\le10(d-\ell)$, whence $d=(d-\ell)+\ell\le11(d-\ell)$. Multiplying by $\ell\ge0$ gives $11\ell\le10d$, which is the desired inequality for $L$. For $F$, note that $11\ell\le10d$ implies $\ell/d\le10/11<26/27$, hence $27\ell\le26d$, the desired inequality for $F$.

*Case 2: $\ell\ge11$.* Apply Lemma 3.3 to the two length-$11$ windows that begin at $p$ and $q$: they are equal, so the two positions lie in blocks with the same source letter and the same block offset $r$. Say $p$ lies in the block belonging to $S[i]$ at offset $r$, and $q$ lies in the block belonging to $S[j]$ at offset $r$, with $i<j$. Both images begin with the source letter, and comparing the $r$ letters preceding $p$ and $q$ (which are the same initial segment of the block $B(S[i])=B(S[j])$ of length $r$) shows that the extended factors
$$B(S)[p-r,p+\ell)=B(S)[q-r,q+\ell)$$
of length $E:=r+\ell$ are equal as well.

We now pull this equality back to the source word. *Claim.* There is an integer $m\ge1$ such that
$$S[i,i+m)=S[j,j+m)\qquad\text{and}\qquad |B(S[i,i+m))|\ge E.$$
Indeed, compare the images from the block boundaries $p-r$ and $q-r$. Their first letters are $S[i]$ and $S[j]$, and since the images begin with the source letter, these first letters are equal; hence $S[i]=S[j]$, so the two blocks $B(S[i])$ and $B(S[j])$ are equal. If $E\le|B(S[i])|$, take $m=1$. Otherwise delete the two equal complete blocks; the remaining images, beginning at the next block boundaries, have a common prefix of length $E-|B(S[i])|$, and we repeat the argument. The process terminates because $E$ decreases at each step. At the final step a positive number $E'\ge1$ of letters remains, so at least one letter is compared, the first letters again agree, and the whole corresponding blocks coincide; this is the "rounding up" of the last partially covered block. The resulting source segment satisfies the claim.

Set $D=j-i$; then $D\ge1$. If $D=N$, then $S[i,i+N)$ is a cyclic shift of $U$, and the image length $|B(S[i,i+N))|$ equals $|B(U)|$: the length of $B(W)$ is $\sum_a(\text{number of occurrences of }a\text{ in }W)\,|B(a)|$, and a cyclic shift has the same number of occurrences of each letter. The block boundaries $p-r$ and $q-r$ are therefore at distance exactly $|B(U)|$, that is, $d=q-p=|B(U)|$, contrary to the choice of $d$. Hence $D\ne N$.

We may therefore apply $G_{11}(U)$ to the two equal source factors $S[i,i+m)$ and $S[j,j+m)$ at distance $D\ne N$. This gives $11m\le10D$, and since $D>0$ it follows that $m<D$ and that $D\le11(D-m)$.

It remains to compare the two distances $d$ and $D$. The boundary $p-r$ is the start of block $i$ and $q-r$ the start of block $j$, so $d$ is exactly the total length of the $D$ image blocks number $i,i+1,\dots,j-1$. Each of these blocks has length at most $M$, hence
$$d\le MD.$$
On the other hand, by the claim the first $m$ of these blocks have total length at least $E=r+\ell$, and each of the remaining $D-m$ blocks has length at least $13$ (all images have length at least $13$); hence
$$d\ge r+\ell+13(D-m)\ge \ell+13(D-m),$$
because $r\ge0$. Thus $d-\ell\ge13(D-m)$.

From $D\le11(D-m)$ we get $13D\le143(D-m)$, and since $D-m\le(d-\ell)/13$ we obtain
$$13D\le 11(d-\ell).$$
Multiplying by $M$ and using $d\le MD$ gives
$$13d\le13MD\le 11M(d-\ell).$$
For $B=L$ we have $M=13$, so $13d\le143(d-\ell)$, that is, $d\le11(d-\ell)$, which is exactly $11\ell\le10d$. For $B=F$ we have $M=31$, so
$$13d\le341(d-\ell)\le351(d-\ell)=13\cdot27(d-\ell),$$
because $11\cdot31=341\le351=13\cdot27$; hence $d\le27(d-\ell)$, that is, $27\ell\le26d$. Both are precisely the inequalities required by (3.1) for $K'=11$ and $K'=27$. This proves the lemma. $\square$

The numbers $11$ and $27$ are not arbitrary: $11$ is the window length needed in Lemma 3.3, while $27$ is the smallest integer for which the block expansion $31$ can be paid for by the factor $13$, the numerical coincidence being $11\cdot31=341\le351=13\cdot27$. The hypothesis $|U|\ge2$ is genuinely needed: the one-letter word $U=0$ satisfies $G_{11}$ vacuously (only the exempt distance $N=1$ is available), yet $G_{11}(L(0))$ and $G_{27}(F(0))$ both fail, because $L(0)$ begins and ends with $0$ and so its square has two adjacent equal letters.

### 3.4 Seeds and the length lemma

The lifting lemma is useful only if we can supply words $U$ satisfying $G_{11}$ at every length scale. This is the purpose of the present subsection. The base cases are the following seven words; the last column is the maximal value of $\ell/d$ over all pairs of equal factors of $U^2$ with distance $d\ne|U|$, where $\ell$ is the length of the match.

| $\lvert U\rvert$ | $U$ | maximum $\ell/d$ |
|---:|---|---:|
| $2$ | `02` | $0$ |
| $3$ | `012` | $0$ |
| $4$ | `0102` | $1/2$ |
| $6$ | `010212` | $1/2$ |
| $8$ | `01021012` | $2/3$ |
| $12$ | `010201210212` | $3/4$ |
| $18$ | `010201202101210212` | $3/4$ |

Every entry is at most $10/11$, so each of these words satisfies $G_{11}$ by the equivalence following Definition 3.1; each ends in $2$. The table is verified as follows: for each $d=1,2,\dots,2|U|-1$ with $d\ne|U|$, scan $U^2$ from left to right and compare $U^2[t]$ with $U^2[t+d]$, recording the maximal length $m_d$ of a run of consecutive equalities; then the displayed maximum is $\max_d m_d/d$. Equivalently — and this is the form used in the formal development — one checks the integer statement that, at every position and for every distance $d\ne|U|$, the run of equalities cannot reach the first length $d-\lfloor(d-1)/11\rfloor$ that would violate $11\ell\le10d$. The word of length $26=13\cdot2$ that we need in the induction is $L(02)$, which has length $26$, ends in $L(2)$, hence in $2$, and satisfies $G_{11}$ by the lifting lemma applied to $02$.

**Lemma 3.6 (length lemma).** For every integer $n\ge2$ there is a word $U$ over $\{0,1,2\}$ such that
$$n<|U|\le\frac{3n}{2},$$
$U$ ends in $2$, and $G_{11}(U)$ holds. If $n\ge26$, one may in addition require $U=L(V)$ for a word $V$ satisfying $k<|V|\le3k/2$, ending in $2$, and satisfying $G_{11}(V)$, where $k=\lfloor n/13\rfloor$.

*Proof.* We argue by strong induction on $n$. For $2\le n<26$, take the least length $m$ in the set $\{3,4,6,8,12,18,26\}$ with $m>n$, and take for $U$ the corresponding word from the seed table (for $m=26$, the word $L(02)$). The inequalities $n<m\le3n/2$ are checked case by case: $m=3$ occurs only for $n=2$; $m=4$ only for $n=3$; $m=6$ for $n=4,5$; $m=8$ for $n=6,7$; $m=12$ for $8\le n\le11$; $m=18$ for $12\le n\le17$; and $m=26$ for $18\le n\le25$, in which cases $26\le 3n/2$ because $n\ge18$. This gives the base cases.

Now let $n\ge26$ and put $k=\lfloor n/13\rfloor$. Then $2\le k<n$, so the induction hypothesis applies to $k$: it gives a word $V$ with $k<|V|\le3k/2$, ending in $2$, and satisfying $G_{11}(V)$. Set $U=L(V)$. Then $|U|=13|V|$ and, since $|V|\ge k+1$,
$$13|V|\ge13(k+1)>n,$$
the last inequality because $n=13k+r$ with $0\le r\le12$. Similarly
$$13|V|\le13\cdot\frac{3k}{2}=\frac{39k}{2}\le\frac{3n}{2}.$$
The word $U$ ends in $L(2)$, which ends in $2$. Finally $|V|>k\ge2$, so $|V|\ge3\ge2$, and Lemma 3.5 gives $G_{11}(L(V))$, that is, $G_{11}(U)$. This completes the induction. $\square$

The length lemma is the quantitative heart of the density argument: no matter how close $\alpha$ is to $2$, we can find a suitable $U$ of length just above $1/(2-\alpha)$, and with a controlled overshoot of at most a factor $3/2$. In the formal development the seeds and the induction are the theorems `seeds` and `witnesses`, with `grow` supplying $L$.

### 3.5 Covering the window $(2-1/27,2)$

We now assemble the construction. It is convenient to state it as a counterexample-producing proposition.

**Proposition 3.7.** Let $\alpha$ be a real number with $2-1/27<\alpha<2$. Then there is a certificate over the alphabet $\{0,1,2\}$, that is, a finite word $x$ over $\{0,1,2\}$ and a non-erasing morphism $h\colon\{0,1,2\}^*\to\{0,1,2\}^*$ with $\operatorname{ce}(x)\ge\alpha>\operatorname{ce}(h(x))$. Consequently, no set of patterns characterises $H_\alpha$ over the three-letter alphabet; by the transport lemma of Section 3.7 the same holds over every alphabet with at least three letters.

*Proof.* Put $\delta=2-\alpha$, so that $0<\delta<1/27$, and let $n=\lfloor1/\delta\rfloor$. Since $1/\delta>27$, we have $n\ge27$. By Lemma 3.6, applied at scale $n\ge26$, there is a word $V$ such that, with $U=L(V)$,
$$n<|U|\le\frac{3n}{2},$$
$U$ ends in $2$, and $G_{11}(U)$ holds. Write $U=W2$, where $W$ is the word obtained by deleting the final letter of $U$, and set
$$N=|U|,\qquad R=|F(U)|.$$
By (3.2), $R\le20N$. We record the two crucial estimates:
$$N\delta>1\qquad\text{and}\qquad R\delta\le20N\delta\le20\cdot\frac{3n}{2}\cdot\delta=30n\delta\le30<31. \qquad(3.3)$$
Here the first inequality uses that $N$ is an integer with $N>n=\lfloor1/\delta\rfloor$, hence $N\ge n+1>1/\delta$; the last inequality uses $n\delta\le1$, which holds because $n=\lfloor1/\delta\rfloor\le1/\delta$.

Now set
$$x=UW=W2W.$$
Then $|x|=2N-1$, and $x$ has period $N$ with match length $N-1$: indeed $x[0,N-1)=W=x[N,2N-1)$. Hence $x$ contains a repetition of exponent
$$\frac{(2N-1)}{N}=2-\frac1N>2-\delta=\alpha,$$
so $x\in H_\alpha$.

Consider the image $F(x)$. Since $U=W2$, we have $F(U)=F(W)F(2)$ and $|F(2)|=31$, so
$$F(U)^2=F(W)F(2)F(W)F(2)=F(x)F(2).$$
Thus $F(x)=F(U)F(W)$ is exactly $F(U)^2$ with the final block $F(2)$ of $31$ letters deleted, and in particular $|F(x)|=2R-31$.

We claim that every repetition in $F(x)$ has exponent strictly smaller than $\alpha$. Let $y$ be a factor of $F(x)$ of length $p+\ell$ with period $p$, where $p\ge1$ and $\ell\ge1$; its exponent is $(p+\ell)/p$. We distinguish two cases.

*Case $p=R$.* The factor is contained in $F(x)$, so $p+\ell\le|F(x)|=2R-31$, and therefore
$$\frac{p+\ell}{p}\le\frac{2R-31}{R}=2-\frac{31}{R}.$$
By (3.3) we have $R\delta<31$, that is, $31/R>\delta$, and consequently $2-31/R<2-\delta=\alpha$.

*Case $p\ne R$.* The word $F(x)$ is a prefix of $F(U)^2$, so the two length-$\ell$ slices of $y$ at distance $p$ are equal factors of $F(U)^2$ at a distance different from $|F(U)|=R$. Since $G_{27}(F(U))$ holds by Lemma 3.5, the gap condition gives $27\ell\le26p$, hence
$$\frac{p+\ell}{p}\le1+\frac{26}{27}=2-\frac{1}{27}<\alpha,$$
where the last inequality is the hypothesis $2-1/27<\alpha$.

Every repetition in $F(x)$ therefore has exponent at most $\max\{2-31/R,\,2-1/27\}<\alpha$, so no factor of $F(x)$ has exponent at least $\alpha$; that is, $\operatorname{ce}(F(x))<\alpha$. Since $\operatorname{ce}(x)\ge2-1/N>\alpha$, the pair $(x,F)$ is a certificate over $\{0,1,2\}$, and Corollary 2.3 shows that no pattern set characterises $H_\alpha$ over that alphabet. The passage to alphabets with more than three letters is described in Section 3.7. $\square$

A few remarks are in order. First, the two cases $p=R$ and $p\ne R$ exhaust all possible periods. When $p>R$, the gap condition $G_{27}$ covers the distance $p$ just as it covers distances below $R$; alternatively, the length bound alone already excludes this case, since for $p>R$ one has $(p+\ell)/p\le|F(x)|/p<|F(x)|/R=2-31/R<\alpha$. Second, the argument does not impose any lower bound on the distance of $\alpha$ from $2$: for every $\alpha\in(2-1/27,2)$ the integer $n=\lfloor1/\delta\rfloor$ is finite and at least $27$, and Lemma 3.6 applies uniformly. The reason the window stops at $2-1/27$ is only the uniform bound $2-1/27$ supplied by $G_{27}$ in the second case; the actual maximal exponent of $F(x)$ is often considerably smaller, but the lifting lemma guarantees only the uniform bound.

As a concrete illustration, let us record what the construction produces for $\alpha=1.99$. Here $\delta=1/100$ and $n=100$, and Lemma 3.6 gives $|U|=|L(V)|=104$ with $V$ of length $8$; one computes $R=|F(U)|=1982$ and $|F(x)|=3933$. The exact maximal exponent of $F(x)$ is $3933/1982=2-31/1982\approx1.98436$, attained at period $R$, while the maximal exponent among the other periods is $15/8$; and $x$ has exponent $207/104=2-1/104>1.99$. So in this example $F(x)$ misses containing a $1.99$-power by a comfortable margin; the estimate $2-1/27$ used in the proof is a uniform worst case.

### 3.6 Finite certificates bridging $(4/3,63/32]$

The construction of Section 3.5 covers the window $(2-1/27,2)$, whose lower end is $2-1/27\approx1.962963$. To reach down to $4/3$ we use finite certificates. The following table is due to Ferudun [2, Section 6, Proposition 6.1]; we reproduce it here because it is needed for the completeness of the argument, and we have re-certified every entry independently (see also Section 7). The letters are again $0,1,2$, with $2$ the distinguished letter, and $f_1,f_2,f_3$ are the non-erasing morphisms given by the triples
$$f_1=(0,1,12),\qquad f_2=(0,1,212),\qquad f_3=(0,12,102),$$
where a triple lists $f(0),f(1),f(2)$.

| $N$ | $W$ | $f$ | $b$ | $2-1/N$ |
|---:|---|---|---:|---:|
| $2$ | `0` | $f_1$ | $4/3$ | $3/2$ |
| $4$ | `010` | $f_2$ | $3/2$ | $7/4$ |
| $6$ | `02101` | $f_3$ | $7/4$ | $11/6$ |
| $8$ | `1020120` | $f_3$ | $11/6$ | $15/8$ |
| $12$ | `10121020120` | $f_3$ | $15/8$ | $23/12$ |
| $16$ | `102012101202101` | $f_3$ | $23/12$ | $31/16$ |
| $24$ | `10201202102012101202101` | $f_3$ | $31/16$ | $47/24$ |
| $32$ | `1020121012021020120210121020120` | $f_3$ | $47/24$ | $63/32$ |

In row $N$ the word $W$ has length $N-1$, so that $x=W2W$ has length $2N-1$ and period $N$ with match length $N-1$; hence $x$ has exponent $2-1/N$ and belongs to $H_\alpha$ for every $\alpha\le2-1/N$. The image $y=f(x)$ has maximum exponent exactly $b$ (in the notation of Section 2, $\operatorname{ce}(y)=b$), so $y\notin H_\alpha$ for every $\alpha>b$. Hence row $N$ excludes the interval
$$b<\alpha\le 2-\frac1N,$$
and the pair $(x,f)$ is a certificate, in the sense of Section 2.6, for this interval.
The rows are designed so that they fit together: the value of $b$ in each row is exactly the upper endpoint $2-1/N$ of the preceding row. Thus the first row excludes $(4/3,3/2]$, the second $(3/2,7/4]$, the third $(7/4,11/6]$, and so on, and the last row excludes $(47/24,63/32]$; the union is
$$\left(\frac43,\frac{63}{32}\right].$$

The entries $b$ are verified by exact computation. For a word $y$, every factor of $y$ with period $d$ corresponds to a run of equalities $y[t]=y[t+d]$, $y[t+1]=y[t+1+d],\dots$; if $m_d$ is the maximal length of such a run, then the maximal exponent of a factor with period $d$ is $1+m_d/d$, and the maximum exponent of $y$ is $\max_{1\le d<|y|}(1+m_d/d)$. This maximum has been computed exactly, in rational arithmetic, for each of the eight rows. In the first row $y=0120$ the only equal letters are the first and the last, at distance $3$, so the maximal exponent is $1+1/3=4/3$. In the remaining rows $b$ has the form $2-1/k$ with $k=2,4,6,8,12,16,24$; for these rows one checks the equivalent finite statement that for every position $t$ and every $d$ the equality cannot persist to the first forbidden length $d-\lfloor(d-1)/k\rfloor$. This is the same integer audit that appears in the verification of the seed table in Section 3.4, and it avoids any appeal to floating-point arithmetic.

Two remarks on the formalisation. First, the formal proof uses the same eight words $W$ and the same morphisms $f_1,f_2,f_3$ as the table, but a different certificate mechanism: rather than tabulating the maximal exponent $b$, it uses the criterion `shortCert`, which turns an explicitly kernel-checked finite audit — no match at distance $d$ reaches the first forbidden length $d-\lfloor(d-1)/k\rfloor$ — into the statement that the image has no $\alpha$-power for $\alpha>2-1/k$. For the rows in question this is exactly the bound $\alpha>b$ with $b=2-1/k$, and the first row is handled by the explicit obstruction $y=0120$. The interval decomposition is therefore identical: the formal certificates cover $(4/3,3/2]$, $(3/2,7/4]$, and so on through $(47/24,63/32]$, with all finite checks performed by the kernel. Second, the table itself, including the choice of the words $W$ and the morphisms $f_i$, is due to Ferudun; our contribution here is the independent re-certification of every row and the integration of the table with the infinite construction of Section 3.5.

### 3.7 The sharp threshold for $s\ge3$ and $1<\alpha<2$

We now assemble the classification for alphabets with at least three letters. Recall that a pattern is a non-empty word over a variable alphabet, and that a pattern set may be infinite. The positive direction uses just two patterns.

**Lemma 3.8 (positive direction).** Let $\Sigma$ be a finite alphabet with $s=|\Sigma|\ge1$ letters, and let $\alpha$ be a real number with $1<\alpha\le1+1/s$. Then a word $x$ over $\Sigma$ contains an $\alpha$-power occurrence if and only if $x$ contains a match of one of the two patterns $XX$ and $XYX$. Consequently $H_\alpha$ is characterised by the two-pattern set $\{XX,XYX\}$.

*Proof.* This is the argument of Section 2.7, repeated here for convenience. If $x$ contains an $\alpha$-power occurrence, then there are $i,p,\ell\ge1$ with $x[i,i+\ell)=x[i+p,i+p+\ell)$ and $p+\ell\ge\alpha p$. Since $\ell\ge1$, the first letters of the two equal factors coincide: $x[i]=x[i+p]$. Thus $x$ contains two equal letters.

Conversely, suppose that $x$ contains two equal letters. Look at the prefix of $x$ of length $\min(|x|,s+1)$. If $|x|\le s+1$ this prefix is all of $x$, and it contains the given pair of equal letters; if $|x|>s+1$ then among its $s+1$ letters two are equal by the pigeonhole principle. In either case there are positions $i<j$ with $x[i]=x[j]$ and $d:=j-i\le s$. The factor $x[i,j+1)$ has length $d+1$ and period $d$, because its first and last letters agree: $x[i]=x[j]=x[i+d]$. Its exponent is
$$\frac{d+1}{d}=1+\frac1d\ge1+\frac1s\ge\alpha.$$
Hence $x\in H_\alpha$.

Finally, the presence of two equal letters is equivalent to a match of $XX$ or $XYX$. If the two equal letters are adjacent, take $X$ to be the one-letter word consisting of that letter, and match $XX$. If they are not adjacent, substitute $X$ by the letter $x[i]$ and $Y$ by the non-empty word $x[i+1,j)$, and match $XYX$. Conversely, a match of $XX$ gives two equal letters because the two copies of the image of $X$ are equal and non-empty; a match of $XYX$ gives two equal letters because the first letters of the two copies of the image of $X$ coincide. So $H_\alpha$ is exactly the set of words matching $XX$ or $XYX$. $\square$

We now turn to the negative direction. First, the counterexamples of Sections 3.5 and 3.6 and of the elementary construction below live over three letters; the following embedding argument transports them to any alphabet with at least three letters.

**Lemma 3.9 (transport).** Let $\Sigma$ be an alphabet with $|\Sigma|\ge3$, and suppose that there are a word $x$ over $\{0,1,2\}$ and a non-erasing morphism $f$ on $\{0,1,2\}^*$ with $\operatorname{ce}(x)\ge\alpha>\operatorname{ce}(f(x))$. Then no set of patterns characterises $H_\alpha$ over $\Sigma$.

*Proof.* Choose an injection $e\colon\{0,1,2\}\to\Sigma$; this is possible because $|\Sigma|\ge3$. Extend $e$ letterwise to a morphism $e\colon\{0,1,2\}^*\to\Sigma^*$, choose a non-erasing retraction $g\colon\Sigma^*\to\{0,1,2\}^*$ with $g(e(c))=c$ for $c\in\{0,1,2\}$ and $g(d)=0$ for every letter $d$ of $\Sigma$ outside the image of $e$, and put $h=e\circ f\circ g$, a non-erasing morphism on $\Sigma^*$. Renaming letters along the injection $e$ preserves factors up to relabelling: for every word $W$ over $\{0,1,2\}$ the map $e$ induces a length-preserving bijection between the factors of $W$ and the factors of $e(W)$, and it preserves their periods. Hence $\operatorname{ce}(e(W))=\operatorname{ce}(W)$ for every such $W$. Since $h(e(x))=e(f(g(e(x))))=e(f(x))$, we obtain
$$\operatorname{ce}(e(x))=\operatorname{ce}(x)\ge\alpha>\operatorname{ce}(f(x))=\operatorname{ce}(e(f(x)))=\operatorname{ce}(h(e(x))).$$
Thus $(e(x),h)$ is a certificate over $\Sigma$, and Corollary 2.3 shows that no set of patterns characterises $H_\alpha$ over $\Sigma$. $\square$

**Lemma 3.10 (elementary negative direction).** Let $\Sigma$ be an alphabet with $s=|\Sigma|\ge2$ letters, and let $\alpha$ be a real number with $1+1/s<\alpha\le4/3$. Then no set of patterns characterises $H_\alpha$ over $\Sigma$.

*Proof.* Choose pairwise distinct letters $a_1,\dots,a_s$ of $\Sigma$. Let $x=a_1a_2a_1$; this word has period $2$ with match length $1$, hence exponent $3/2\ge\alpha$, so $x\in H_\alpha$. Define a morphism $f$ by $f(a_2)=a_2a_3\cdots a_s$ and $f(a_j)=a_j$ for $j\ne2$; it is non-erasing. Then
$$f(x)=a_1\,a_2a_3\cdots a_s\,a_1=a_1a_2\cdots a_sa_1.$$
In this word the only two equal letters are the first and the last, at distance $s$; all other letters are distinct from one another and from $a_1$ except for the two occurrences of $a_1$. Hence the only possible period of a repetition is $p=s$, and the match length is exactly $1$, so the maximal exponent of $f(x)$ is
$$\frac{s+1}{s}=1+\frac1s<\alpha.$$
Thus $x\in H_\alpha$ and $f(x)\notin H_\alpha$; more precisely, $\operatorname{ce}(x)\ge3/2\ge\alpha>1+1/s=\operatorname{ce}(f(x))$, so $(x,f)$ is a certificate over $\Sigma$ and Corollary 2.3 gives the claim. $\square$

**Theorem 3.11 (sharp threshold for $s\ge3$).** Let $\Sigma$ be a finite alphabet with $s=|\Sigma|\ge3$ letters, and let $\alpha$ be a real number with $1<\alpha<2$. Then there exists a set of patterns $\mathcal P$, over a variable alphabet, such that for every finite word $x$ over $\Sigma$
$$x\in H_\alpha\quad\Longleftrightarrow\quad x\text{ contains a match of some pattern in }\mathcal P,$$
if and only if $\alpha\le1+1/s$. When $\alpha\le1+1/s$ the two patterns $XX,XYX$ suffice; when $\alpha>1+1/s$ no set of patterns whatsoever works — not even an infinite one, with arbitrarily many variables, and even if empty patterns are admitted.

*Proof.* The positive direction is Lemma 3.8. For the negative direction, assume $1+1/s<\alpha<2$. We have
$$\left(1+\frac1s,\,2\right)=\left(1+\frac1s,\,\frac43\right]\cup\left(\frac43,\,\frac{63}{32}\right]\cup\left(\frac{63}{32},\,2\right).$$
The first interval is covered by Lemma 3.10. The second is covered by Lemma 3.9 together with the certificates of Section 3.6: each row of the table produces a three-letter counterexample for every $\alpha$ in its interval, and the intervals of the eight rows have union $(4/3,63/32]$. For the third interval, note that
$$\frac{63}{32}>\frac{53}{27}=2-\frac{1}{27},$$
because $63\cdot27=1701>1696=32\cdot53$; hence $(63/32,2)\subseteq(2-1/27,2)$, and Proposition 3.7 (transported by Lemma 3.9) gives a three-letter counterexample for every $\alpha$ in this interval. The three intervals cover $(1+1/s,2)$, so no pattern set works for any $\alpha>1+1/s$. $\square$

Let us stress the two features of this theorem that are essential for the application to the original problem. First, the negative direction is uniform over all pattern sets: the set of patterns may be infinite, the variables are unconstrained, and even empty patterns are allowed; the certificate criterion (Corollary 2.3) rules out all of them at once. Second, the positive direction uses only the two patterns $XX$ and $XYX$, so the threshold is attained in the strongest possible form. The classification for $s\ge3$ and $1<\alpha<2$ is therefore complete, with equality $\alpha=1+1/s$ falling on the positive side.

Together with the finite certificates of Section 3.6 and the elementary argument of Lemma 3.10, the infinite construction of Section 3.5 completes the negative half for every $\alpha\in(1+1/s,2)$; the ranges $\alpha>2$, the small alphabets, and the quantifier over all finite alphabets are treated in Sections 4–6. The proof of Theorem 3.11 has been formalised in Lean: the statements corresponding to the lifting lemma, the construction, the finite certificates and the classification are `liftGap`, `witnesses`, `ternary`, `shortCert` and `classification`, with `low_iff` for the positive direction. Section 7 describes the verification in detail.


## 4. Non-integer $\alpha>2$: binary counterexamples

In this section we prove the negative half of the classification for exponents larger than $2$: for every non-integer real $\alpha>2$ one can find a binary word $x$ and a non-erasing morphism $f$ on the two-letter alphabet such that $x$ has an $\alpha$-power while $f(x)$ does not. By the closure lemma of Section 2, this rules out the existence of a pattern set characterising $H_\alpha$ over a two-letter alphabet; by injective renaming it rules them out over every alphabet of size at least $2$. The whole section therefore stands on one certificate criterion, one periodic binary construction, and an elementary counting lemma.

Throughout, fix a non-integer real $\alpha>2$ and write

$$k=\lfloor\alpha\rfloor\ge 2,\qquad \beta=\alpha-k\in(0,1),\qquad \delta=1-\beta=k+1-\alpha.$$

The integer $k$ is the integer part of $\alpha$ and $\delta\in(0,1)$ measures the distance from $\alpha$ to the next integer. The strategy is simple. If $u$ ends in $1$, $v$ is $u$ without its last letter and $x=u^k v$, then $x$ is a prefix of $u^\omega$ and its period-$|u|$ repeat has exponent $k+1-1/|u|$, which is at least $\alpha$ when $|u|$ is large. For a suitable non-erasing $f$, the word $f(x)$ is $f(u)^{k+1}$ with the final block $f(1)$ deleted; long periods are destroyed by the deletion, short ones by a hypothesis on $f(u)$. The three subsections below make each step precise.

The material of this section adapts Sections 3–5 of Ferudun's 2026 preprint [2]; the formulation of the certificate criterion, the binary morphisms $\mu$ and $\sigma$, the lifting lemma, and the way the three cases are pieced together are taken over from, or modelled on, that source. We repeat the arguments in full because the preprint is unrefereed and because we need them for every non-integer $\alpha>2$, not merely for a restricted range.

### 4.1 The certificate criterion

We first isolate a sufficient condition for a pair $(x,f)$ to be a counterexample. Let $u$ be a non-empty binary word ending in $1$, let $v$ be the word obtained by deleting the last letter of $u$, so that $u=v1$, and let $f$ be a non-erasing morphism of the two-letter alphabet. Put

$$x=u^k v,\qquad U=f(u),\qquad R=|U|,\qquad z=f(1).$$

Since $u$ ends in $1$, the last letter of $u^{k+1}$ is the last letter of $u$, hence

$$u^{k+1}=u^k v\,1=x1,$$

so $x$ is $u^{k+1}$ with its last letter deleted. Similarly $U^{k+1}=U^k f(v)\,z$, and $f(x)=U^k f(v)$ is $U^{k+1}$ with the final block $z$ deleted. Note that $x$ is a prefix of $u^\omega$ of length $(k+1)|u|-1$, and $f(x)$ is a prefix of $U^{k+1}$, hence of $U^\omega$.

For a non-empty word $U$ over an alphabet and a positive integer $c$, we say that property $C_c(U)$ holds if the following is true:

> in the periodic word $U^\infty$, whenever two fragments of the same length $\ell$ at distance $p$ coincide, where $0<p<|U|$, then $3\ell\le cp$.

In other words, $C_c(U)$ forbids repeats of exponent larger than $1+c/3$ at all periods strictly smaller than the block length $|U|$. Only periods below $|U|$ are constrained; the periodic repeat of period exactly $|U|$ itself is of course present and is not excluded.

**Theorem 4.1** (certificate criterion). *Let $u$ be a non-empty binary word ending in $1$, let $v$ be $u$ with its last letter deleted, let $f$ be a non-erasing morphism, and put $x=u^kv$, $U=f(u)$, $R=|U|$, $z=f(1)$. Suppose that for some positive integer $c$ the following four conditions hold:*

$$1\le \delta|u|,\qquad \delta R<|z|,\qquad C_c(U),\qquad 1+\frac{c}{3}<\alpha. \qquad\qquad (4)$$

*Then $x\in H_\alpha$ and $f(x)\notin H_\alpha$.*

*Proof.* We first show that $x$ has an $\alpha$-power. Since $x$ is a prefix of $u^\omega$ of length $(k+1)|u|-1$, the two fragments of $x$ starting at positions $0$ and $|u|$ and of length $\ell=k|u|-1$ coincide, because subtracting one period from each position of the periodic word $u^\omega$ identifies them. Also $\ell\ge1$ since $k\ge2$, and the fragment length is

$$|u|+\ell=(k+1)|u|-1=k|u|+|u|-1.$$

Its exponent is

$$\frac{k|u|+|u|-1}{|u|}=k+1-\frac{1}{|u|}\ge k+\beta=\alpha,$$

where the inequality is exactly $1-1/|u|\ge\beta$, that is, $\delta|u|\ge1$. This is the first condition of (4). Hence $x$ has an $\alpha$-power.

Now suppose, for a contradiction, that $f(x)$ has an $\alpha$-power. Then there are integers $p,\ell\ge1$ and a position $i$ such that the two length-$\ell$ fragments of $f(x)$ starting at $i$ and at $i+p$ coincide and

$$p+\ell\ge\alpha p.$$

Since $f(x)$ is a prefix of $U^\omega$, the factor in question is a factor of the periodic word $U^\omega$. We distinguish two cases according to the size of the period $p$.

*Case $p\ge R$.* The factor has length $p+\ell\le|f(x)|=(k+1)R-|z|$. But the second condition of (4) gives

$$(k+1)R-|z|<(k+1)R-\delta R=(k+1-\delta)R=(k+1-(k+1-\alpha))R=\alpha R\le\alpha p,$$

so $p+\ell<\alpha p$, contradicting $p+\ell\ge\alpha p$.

*Case $0<p<R$.* The two fragments of length $\ell$ at distance $p$ inside the factor are two equal fragments of the periodic word $U^\omega$ at a distance $p$ strictly smaller than $|U|=R$. By $C_c(U)$ we therefore have $3\ell\le cp$, hence

$$p+\ell\le p+\frac{cp}{3}=p\left(1+\frac{c}{3}\right)<\alpha p,$$

where the last inequality is the fourth condition of (4). Again $p+\ell<\alpha p$, a contradiction.

Every possible period falls into one of the two cases ($p=R$ is covered by the first), so $f(x)$ has no $\alpha$-power. ∎

Several remarks are in order. The criterion is asymmetric: $x$ gets its power from the surviving period $|u|$, while $f(x)$ has lost the last block $z$, and the gain of deleting $z$ (measured by $\delta R$) must exceed the resulting shortening of the block (condition $\delta R<|z|$). The first and fourth conditions are inequalities between real numbers; only the third is a statement about an infinite periodic word, and in our applications $c$ is $3$ or $5$, so it can be certified by a finite check on $U$. Finally, the conclusion is precisely what the closure lemma needs: a word in $H_\alpha$ whose image under a non-erasing morphism is outside $H_\alpha$. The criterion is only sufficient, and that is all we shall use.

### 4.2 The periodic-sequence construction

The criterion of the previous subsection reduces the problem for a given $\alpha>2$ to finding a word $u$ and a morphism $f$ satisfying (4). The words $U=f(u)$ we use are images of binary words under one of two equal-length morphisms. Let $W$ be a finite binary word, and define

$$\mu(0)=01,\qquad \mu(1)=10,$$

and

$$\sigma(0)=01,\qquad \sigma(1)=100100110110.$$

Both morphisms extend to words by concatenation. Let $B$ be one of the two morphisms

$$\mu\qquad\text{or}\qquad \sigma\circ\mu .$$

Both are equal-length: every letter is mapped to a word of the same length $m=|B(0)|=|B(1)|$; explicitly $m=2$ for $\mu$ and $m=14$ for $\sigma\circ\mu$. The relevant constants are collected in the following table.

| $B$ | $B(0)$ | $B(1)$ | $m$ | $c$ | $L$ | $P$ |
|---|---|---|---:|---:|---:|---:|
| $\mu$ | $01$ | $10$ | $2$ | $3$ | $4$ | $3$ |
| $\sigma\circ\mu$ | $01100100110110$ | $10010011011001$ | $14$ | $5$ | $27$ | $16$ |

Note that $(\sigma\circ\mu)(0)=\sigma(0)\sigma(1)=01\,100100110110=01100100110110$ and $(\sigma\circ\mu)(1)=\sigma(1)\sigma(0)=100100110110\,01=10010011011001$, so the second row is exactly the morphism $\sigma\circ\mu$. Both morphisms have the following two elementary properties, which are used in the proof of the lifting lemma:

$$B(0)\ \text{begins with}\ 0,\quad B(1)\ \text{begins with}\ 1,$$

and the last letters of $B(0)$ and $B(1)$ differ: for $\mu$ they are $1$ and $0$, and for $\sigma\circ\mu$ they are $0$ and $1$. Thus each image begins with its source letter, and the two images can be told apart by their final letters.

Fix a row of the table. We shall need two local facts about the image sequence $B(W^\infty)$ of a binary word $W$ whose periodic word $W^\infty$ contains no cube, that is, no factor $000$ or $111$. Write $m,c,L,P$ for the constants of the row, and for a word $w=w_0w_1w_2w_3$ let $B(w)=B(w_0)B(w_1)B(w_2)B(w_3)$ be its image.

**(A) Alignment.** The $L$-letter window starting at any position of $B(W^\infty)$ determines the offset of that position within its $B$-block. Equivalently, for every four-letter word $w$ over $\{0,1\}$ without $000$ and $111$, and every $r\in\{0,\dots,m-1\}$, the word $B(w)[r,r+L)$ determines $r$: if $B(w)[r,r+L)=B(w')[r',r'+L)$ for two such data, then $r=r'$.

**(B) Short-period separation.** For every $p$ with $1\le p<P$ that is not a multiple of $m$, for every four-letter word $w$ without $000$ and $111$, and every $r\in\{0,\dots,m-1\}$, the two words

$$B(w)[r,r+t)\quad\text{and}\quad B(w)[r+p,r+p+t),\qquad t=\left\lfloor\frac{cp}{3}\right\rfloor+1,$$

are different.

Why do these two facts suffice for all positions of $B(W^\infty)$, and why are four source letters enough to test them? Both windows we need to inspect have length at most the size of three blocks: $L\le 3m$, and for the relevant $p$ and $t$ one checks $p+t\le 3m$. Since the starting position is at offset $r<m$ in its block, the window ends before the end of the fourth block:

$$(m-1)+L\le 4m-1,\qquad (m-1)+p+t\le 4m-1 .$$

For the first row this reads $1+4=5\le 7$ and $1+3=4\le 7$; for the second row it reads $13+27=40\le 55$ and $13+41=54\le 55$. Hence the windows are completely described by four consecutive source letters. Moreover, if $W$ is a binary word with $C_3(W)$ and $|W|\ge2$, then $W^\infty$ contains no $000$ and no $111$: three equal consecutive letters would give two equal fragments of length $2$ at distance $1$, violating $C_3$ since $3\cdot2>3\cdot1$. Every four-letter window of $W^\infty$ is therefore one of the ten words without $000$ and $111$, and every position of $B(W^\infty)$ is represented by one of the instances tested in (A) and (B).

The two local facts are finite statements, and we verified them by the following exhaustive computation. For each row of the table, loop over the ten four-letter words $w$ over $\{0,1\}$ that avoid $000$ and $111$; compute $y=B(w)$; then for each offset $r=0,\dots,m-1$ record the key $y[r,r+L)$ and check that it has not previously been recorded with a different offset (this is assertion (A)), and for each $p=1,\dots,P-1$ with $p\not\equiv0\pmod m$ check that $y[r,r+t)\ne y[r+p,r+p+t)$ with $t=\lfloor cp/3\rfloor+1$ (this is assertion (B)). For the first row this is $20$ starting positions, giving $10$ distinct keys and $20$ short-period comparisons; for the second row it is $140$ starting positions, giving $80$ distinct keys and $1960$ comparisons. In both rows there is no key collision and every comparison is a difference. The accompanying programs reproduce these counts, and an independent re-implementation confirms them.

Thus (A) and (B) hold for every binary word avoiding $000$ and $111$, not only for periodic source words, because the argument above used only four consecutive source letters.

### 4.3 Lifting $C_3$ to $C_c$

The local facts of the previous subsection are designed to lift the combinatorial hypothesis on the source word to the repetition hypothesis needed for the target word.

**Lemma 4.2** (lifting lemma). *Let $W$ be a binary word with $|W|\ge2$ and $C_3(W)$. Then $C_c(B(W))$ holds for each row of the table, with the corresponding constants $m,c,L,P$.*

Recall that $C_3(W)$ means that in $W^\infty$, equal fragments of length $\ell$ at distance $0<p<|W|$ satisfy $3\ell\le3p$, i.e. $\ell\le p$: the source word has no repetition of exponent exceeding $2$ at periods below its length. Also $B(W)^\infty=B(W^\infty)$ because $B$ is a morphism, and $|B(W)|=m|W|$ because $B$ is equal-length.

*Proof.* Let $N=|W|$. Suppose that two equal fragments of length $\ell$ at distance $p$ occur in $B(W)^\infty=B(W^\infty)$, that $0<p<mN$, and that

$$3\ell>cp.$$

We shall derive a contradiction. Write the source word periodically as $s_j=W[j]$ for $j\in\mathbb Z$, so that $B(W^\infty)$ is obtained by replacing $s_j$ with the fixed word $B(s_j)$.

*Step 1: the distance is a multiple of the block length.* Since $3\ell>cp$, the length $\ell$ is an integer strictly larger than $cp/3$, hence

$$\ell\ge\left\lfloor\frac{cp}{3}\right\rfloor+1=t.$$

If $p<P$ and $p$ is not a multiple of $m$, the first $t$ letters of the two equal fragments would be two equal length-$t$ fragments at distance $p$, contradicting assertion (B). Hence, if $p<P$, then $m\mid p$. If on the other hand $p\ge P$, then $\ell>cp/3\ge cP/3$, and the constants of the table give $cP/3<L$: for the first row $cP/3=3<4=L$, and for the second row $cP/3=80/3<27=L$. Hence $\ell\ge L$, and the first $L$ letters of the two equal fragments are equal; by assertion (A) the two starting positions have the same offset $r$ in their blocks, which again means $m\mid p$. Thus in all cases $m\mid p$.

*Step 2: the fragments cover more than $d$ source blocks.* Write $p=md$. Since $0<p<mN$, we have $0<d<N$. As $c\ge3$, we get

$$3\ell>cp\ge3p,$$

so $\ell>p=md$, and in particular $\ell>p\ge m$. Let the first fragment start at position $ma+r$ with $0\le r<m$. The number of consecutive $B$-blocks of the source that this fragment touches is

$$h=1+\left\lfloor\frac{r+\ell-1}{m}\right\rfloor .$$

Since $\ell>p$ and both are integers, $\ell-1\ge p=md$, whence $r+\ell-1\ge md$ and therefore $h\ge d+1>d$.

*Step 3: $h$ source letters coincide at distance $d$.* We show that the $h$ source letters $s_a,s_{a+1},\dots,s_{a+h-1}$ coincide with $s_{a+d},\dots,s_{a+d+h-1}$.

The first fragment contains the last letter of the block starting at $ma$: this letter sits at position $ma+m-1$, which lies in the fragment because $m-1<r+\ell$ (indeed $\ell>p\ge m$ and $r\ge0$). For $1\le k\le h-1$, the first letter of the block starting at $m(a+k)$ lies in the fragment as well: its position inside the fragment is $km-r$, which is non-negative because $k\ge1$ and $r<m$, and is at most $\ell-1$ by the definition of $h$.

The second fragment is the translate by $p=md$ of the first, and it starts at the same offset $r$ in the block starting at $m(a+d)$. Consequently the last letter of the block $a$ in the first fragment corresponds to the last letter of the block $a+d$ in the second, and the first letter of the block $a+k$ in the first fragment corresponds to the first letter of the block $a+d+k$ in the second, for $1\le k\le h-1$. Since the fragments are equal, these corresponding pairs of letters are equal.

Now, every image $B(0),B(1)$ begins with its source letter, and the two images have distinct last letters. Therefore the equality of the last letters of the blocks $a$ and $a+d$ gives $s_a=s_{a+d}$, and the equality of the first letters of the blocks $a+k$ and $a+d+k$ gives $s_{a+k}=s_{a+d+k}$ for $1\le k\le h-1$. Thus $W^\infty$ has two equal fragments of length $h$ at distance $d$.

Since $0<d<N$, property $C_3(W)$ applies to this pair of fragments and yields $3h\le3d$, i.e. $h\le d$. This contradicts $h>d$, and the contradiction proves the lemma. ∎

Observe where the hypothesis $C_3(W)$ is used: only at the very end, to force $h\le d$. It is not a vacuous hypothesis. For instance $W=000$ fails $C_3$, and indeed $B(000)$ has a period smaller than its block length: $\mu(000)=010101$ is a repetition of $01$, and $(\sigma\circ\mu)(000)=0110010011011001100100110110$ likewise has a period shorter than its length.

Two consequences of the lifting lemma will be used repeatedly. First, the words $01$, $10$, $010$, $001$, $00101101$ all satisfy $C_3$; this is a direct finite check, for which the following criterion is convenient. Since a violation of $C_3$ is a pair of equal fragments of length $\ell>p$ at distance $p$, and such a violation is already detected by the prefixes of length $p+1$, it is enough to check that for every $1\le p<N$ and every $0\le r<N$ the two length-$(p+1)$ fragments of $W^3$ starting at $r$ and at $r+p$ are different. This finite test is what we use for the five words above.

Second, applying the lifting lemma with $B=\mu$ to a word $W$ with $C_3$ and $|W|\ge2$ shows that $\mu(W)$ again has $C_3$; starting from $01$ and iterating, we obtain arbitrarily long words $C_3$ with first letter $0$:

$$\mu^j(01)\ \text{has }C_3,\ \text{begins with }0,\ \text{and has length }2^{j+1}\qquad(j\ge0).$$

Indeed $\mu(0)=01$ begins with $0$, so every iterate does, and the lengths double at each application.

### 4.4 The length lemma

The three cases of the next subsection need words with $C_3$ whose length is tightly controlled by a parameter $n$. The following lemma supplies them.

**Lemma 4.3** (length lemma). *For every integer $n\ge3$ and every prescribed last letter $a\in\{0,1\}$ there is a binary word $W$ with $C_3(W)$, last letter $a$, and length $N=|W|$ satisfying*

$$N\ge2,\qquad n<2N,\qquad 4N\le3n. \qquad\qquad (5)$$

*Proof.* We argue by strong induction on $n\ge3$.

If $n=3$, take $W=10$ for $a=0$ and $W=01$ for $a=1$. Then $N=2$, and $3<4=2N$, while $4N=8\le9=3n$.

If $n=4$ or $n=5$, take $W=010$ for $a=0$ and $W=001$ for $a=1$. Then $N=3$, and $n<6=2N$, while $4N=12\le3n$ (as $3n=12$ or $15$). The four base words $01,10,010,001$ have $C_3$ by the direct check noted above.

Now suppose that $n\ge6$ and that the assertion is known for all integers in $[3,n-1]$. Put $j=\lfloor n/2\rfloor$, so that $3\le j<n$. By the induction hypothesis applied to $j$ and to the last letter $1-a$, there is a word $W'$ with $C_3(W')$, length $M=|W'|\ge2$, last letter $1-a$, and

$$j<2M,\qquad 4M\le3j.$$

Let $W=\mu(W')$. Since $M\ge2$ and $C_3(W')$, the lifting lemma for the first row gives $C_3(W)$. Moreover $N=|W|=2M$. The last letter of $W$ is determined by the last letter of $W'$: if $a=0$ then $W'$ ends in $1$ and $\mu(1)=10$ ends in $0=a$; if $a=1$ then $W'$ ends in $0$ and $\mu(0)=01$ ends in $1=a$. Hence $W$ ends in $a$. For the length conditions, $n\le2j+1$ because $j=\lfloor n/2\rfloor$, and $j<2M$, so

$$n\le2j+1<4M=2N .$$

Finally, $4M\le3j$ gives $8M\le6j\le3n$, that is, $4N\le3n$ because $j\le n/2$. This completes the induction. ∎

The construction is uniform: for every $n$ the word $W$ is obtained from the base words $01,10,010,001$ by iterated applications of $\mu$, so the word used in Case 3 is explicit; only its length enters the inequalities.

### 4.5 Three cases covering every non-integer $\alpha>2$

We now apply the criterion (4) to prove the main result of this section. Recall that $\alpha>2$ is a fixed non-integer, $k=\lfloor\alpha\rfloor\ge2$, $\beta=\alpha-k\in(0,1)$ and $\delta=1-\beta=k+1-\alpha$.

**Case 1: $0<\beta\le\frac12$.** Take $u=01$ and $v=0$. Choose $j\ge0$ minimal with $2^{j+1}>1/\beta$, and let

$$U=\mu^j(01),\qquad z=U[1,|U|),\qquad f(0)=0,\quad f(1)=z .$$

Thus $U=0z$ begins with $0$ and has length $R=2^{j+1}>1/\beta$. Since $U$ is one of the iterates above, $C_3(U)$ holds. The word $z$ is non-empty because $R\ge2$. We verify the four conditions of (4) with $c=3$:

* $\delta|u|=2\delta\ge1$, because $\beta\le\frac12$;
* $\delta R=(1-\beta)R<R-1=|z|$, because $R>1/\beta$;
* $C_3(U)$ holds, as just noted;
* $1+\frac{c}{3}=1+\frac33=2<\alpha$, because $\alpha>2$.

By Theorem 4.1, $x=(01)^k0$ lies in $H_\alpha$ while $f(x)$ does not. For example, when $\alpha=\frac52$ we have $k=2$, $R=4$, $U=0110$, $z=110$; then $x=01010$ has exponent $\frac52$, while $f(x)=011001100$ has maximum exponent $\frac94<\frac52$.

**Case 2: $\frac12<\beta\le\frac23$.** Take

$$u=001,\qquad v=00,\qquad f(0)=0,\quad f(1)=101101 .$$

Then

$$U=f(u)=f(0)f(0)f(1)=0\,0\,101101=00101101,\qquad z=f(1)=101101,$$

so $R=|U|=8$ and $|z|=6$. A direct check gives $C_3(U)$ (this is the same finite test as before). The conditions of (4) with $c=3$ are:

* $\delta|u|=3\delta\ge1$, because $\beta\le\frac23$, so $\delta=1-\beta\ge\frac13$;
* $\delta R=8\delta<4<6=|z|$, because $\beta>\frac12$ gives $\delta<\frac12$ and hence $8\delta<4$;
* $C_3(U)$ holds;
* $1+\frac33=2<\alpha$.

Theorem 4.1 therefore applies. As an illustration, for $\alpha=\frac{13}{5}$ we have $k=2$, $\beta=\frac35$, $\delta=\frac25$, and

$$x=u^2v=00100100,\qquad f(x)=00101101\,00101101\,00,$$

so $|x|=8$ and $|f(x)|=18$. The word $x$ has period $3$ and exponent $\frac83\ge\frac{13}{5}$; the word $f(x)$ has maximum exponent $\frac94<\frac{13}{5}$, attained at its period-$8$ prefix of length $18$. (Indeed, periods shorter than $8$ give exponent at most $2$ by $C_3(U)$, and periods at least $8$ give length at most $(k+1)R-|z|=18$ and hence exponent at most $\frac{18}{8}=\frac94$.)

**Case 3: $\frac23<\beta<1$.** Put

$$n=\left\lfloor\frac{1}{\delta}\right\rfloor .$$

Since $\beta>\frac23$ we have $\delta<\frac13$, so $n\ge3$. By the length lemma, applied with parameter $n$ and last letter $0$, there is a binary word $W$ with $C_3(W)$, last letter $0$, length $N=|W|\ge2$, and

$$n<2N,\qquad 4N\le3n .$$

Define

$$u=\mu(W),\qquad f=\sigma,\qquad U=f(u)=\sigma(\mu(W))=(\sigma\circ\mu)(W),\qquad z=\sigma(1).$$

Since $W$ ends in $0$ and $\mu(0)=01$ ends in $1$, the word $u$ ends in $1$. Also

$$|u|=2N,\qquad R=|U|=14N,\qquad |z|=12 .$$

We check the four conditions of (4), this time with $c=5$.

* *First condition.* Because $n=\lfloor1/\delta\rfloor$, we have $1/\delta<n+1$; because $n<2N$ and both are integers, $n+1\le2N$; hence $1/\delta<2N$ and

$$\delta|u|=2\delta N>1 .$$

* *Second condition.* Using $4N\le3n$, i.e. $N\le\frac34n$, and $\delta n\le1$, we get

$$\delta R=14\delta N\le14\delta\cdot\frac34n=\frac{21}{2}\,\delta n\le\frac{21}{2}<12=|z| .$$

* *Third condition.* The word $W$ has $C_3(W)$ and $|W|\ge2$, so the lifting lemma for the second row gives $C_5(U)$.

* *Fourth condition.* Since $k\ge2$ and $\beta>\frac23$, we have

$$1+\frac c3=1+\frac53=\frac83<2+\frac23<k+\beta=\alpha .$$

By Theorem 4.1, $x=u^kv$ (where $v=u$ with its last letter deleted) belongs to $H_\alpha$ while $f(x)=\sigma(x)$ does not. For example, with $\alpha=\frac{14}{5}$ we have $k=2$, $\beta=\frac45$, $\delta=\frac15$, $n=5$; the length lemma gives $W=010$, so $u=011001$, $U=(\sigma\circ\mu)(010)$ has length $42$, $x=u^2v=011001\,011001\,01100$ has length $17$ and exponent $\frac{17}{6}\ge\frac{14}{5}$, and $f(x)$ has length $(k+1)R-|z|=114$, with all exponents bounded by $\max\{\frac{114}{42},\frac83\}=\frac{19}{7}<\frac{14}{5}$.

The three cases cover all possibilities for $\beta$: the intervals

$$\left(0,\frac12\right],\qquad \left(\frac12,\frac23\right],\qquad \left(\frac23,1\right)$$

are disjoint and their union is $(0,1)$, and the endpoints $\frac12$ and $\frac23$ are both included (in the first and second case respectively). Every non-integer $\alpha>2$ yields $k=\lfloor\alpha\rfloor\ge2$ and $\beta=\alpha-k\in(0,1)$, so exactly one of the three cases applies. We have therefore proved:

**Theorem 4.4**. *For every non-integer real $\alpha>2$ there exist a binary word $x$ and a non-erasing morphism $f$ of the two-letter alphabet such that $x\in H_\alpha$ and $f(x)\notin H_\alpha$.*

**Corollary 4.5**. *For every non-integer real $\alpha>2$ and every finite alphabet $\Sigma$ with $|\Sigma|\ge2$, no set of patterns characterises $H_\alpha$ over $\Sigma$.*

*Proof.* Suppose that $P$ were such a set for an alphabet $\Sigma$ with $|\Sigma|\ge2$. Choose an injection $e\colon\{0,1\}\to\Sigma$, and extend it to words letterwise. By Theorem 4.4 there are a binary word $x$ and a non-erasing $f$ with $x\in H_\alpha$ and $f(x)\notin H_\alpha$. The word $e(x)$ is a word over $\Sigma$, and it has an $\alpha$-power because injective renaming preserves and reflects all factor equalities and lengths. Hence $e(x)$ matches some pattern $p\in P$; let $h$ be a non-erasing morphism with $h(p)$ a factor of $e(x)$. Now define a morphism $F$ on $\Sigma$ by $F(e(b))=e(f(b))$ for $b\in\{0,1\}$ and by an arbitrary non-empty word on the remaining letters. Then $F$ is non-erasing, and because $F(e(x))=e(f(x))$ by the morphism property, the closure lemma of Section 2 shows that $e(f(x))$ matches $p$. But the existence of an $\alpha$-power is preserved and reflected by the injective renaming $e$, so $f(x)$ would be in $H_\alpha$, a contradiction. Hence no such $P$ exists. ∎

Notice the stark contrast with integer exponents, for which the situation is entirely different: for an integer $n\ge2$ the set $H_n$ is exactly the set of words containing a factor $y^n$, and the single pattern $X^n$ characterises it over every alphabet at once (a factor of exponent at least $n$ contains, as a prefix, the $n$-th power formed by its first $n$ periods). Thus non-integrality is essential for the negative results of this section.

## 5. Small alphabets

We now treat the two smallest alphabet sizes, where the answer is positive for wider ranges of $\alpha$ and the arguments are elementary. Throughout, a pattern is a non-empty word over a set of variables, and a word matches a pattern if some contiguous factor of it is the image of the pattern under a non-erasing morphism.

### 5.1 One letter

Let $\Sigma=\{a\}$ be a one-letter alphabet. The words over $\Sigma$ are $a^n$ for $n\ge0$. For such a word, every length-$L$ factor is automatically periodic with every period $p<L$, so the only constraint in the definition of an $\alpha$-power is the length. Concretely, $a^n\in H_\alpha$ if and only if there are integers $p,\ell\ge1$ with $p+\ell\le n$ and $p+\ell\ge\alpha p$. Taking $p=1$ and $\ell=n-1$ shows that $a^n\in H_\alpha$ whenever $n\ge\alpha$, while for any witness $p+\ell\le n$ we have $p+\ell\ge\alpha p\ge\alpha$ because $p\ge1$. Hence

$$H_\alpha=\{a^n:n\ge\lceil\alpha\rceil\}.$$

Now let $K=\lceil\alpha\rceil$ and consider the single pattern

$$X^K=\underbrace{XX\cdots X}_{K\ \text{letters}} .$$

A match of $X^K$ in $a^n$ is a contiguous factor of the form $h(X)^K=a^{kK}$ for some $k\ge1$. Such a factor exists in $a^n$ if and only if $n\ge kK$ for some $k\ge1$, that is, if and only if $n\ge K=\lceil\alpha\rceil$. Combining this with the description of $H_\alpha$ we obtain:

**Proposition 5.1**. *Over a one-letter alphabet, the single pattern $X^{\lceil\alpha\rceil}$ characterises $H_\alpha$, for every real $\alpha>1$ (in particular for every non-integer $\alpha>1$).*

Thus the one-letter row of the classification is positive for all non-integer $\alpha>1$, with no upper bound. The pattern $X^{\lceil\alpha\rceil}$ is non-empty, as required.

### 5.2 Two letters

Let now $\Sigma=\{0,1\}$. We consider two pattern sets, namely $\{XX,XYX\}$ for $1<\alpha\le\frac32$ and $\{XX\}$ for $\frac32<\alpha<2$. We treat the two ranges separately, beginning with a combinatorial description of the matched words.

**Lemma 5.2**. *A binary word matches at least one of the patterns $XX$ and $XYX$ if and only if it contains two equal letters.*

*Proof.* If $x$ matches $XX$, then some factor of $x$ is $ww$ with $w$ non-empty; the first letter of $w$ occurs at the two positions $0$ and $|w|$ of this factor, so $x$ has two equal letters. If $x$ matches $XYX$, then some factor of $x$ is $wyw$ with $w,y$ non-empty; the first letter of $w$ occurs at the beginning of the factor and again at the beginning of the final copy of $w$, so again $x$ has two equal letters.

Conversely, suppose that $x$ has equal letters at positions $i<j$. If $j=i+1$, take $X$ to be the common letter: then $x[i,j+1)$ is $XX$ with $h(X)$ the single letter, so $x$ matches $XX$. If $j>i+1$, take $h(X)$ to be the common letter and $h(Y)=x[i+1,j)$; this is non-empty, and $x[i,j+1)$ is $XYX$. In both cases $x$ matches one of the two patterns. ∎

**Lemma 5.3**. *Let $1<\alpha\le\frac32$. A binary word $x$ lies in $H_\alpha$ if and only if it contains two equal letters.*

*Proof.* If $x\in H_\alpha$, then $x$ has a factor of length $p+\ell$ with period $p$, where $p,\ell\ge1$ and $p+\ell\ge\alpha p>p$. The first and the $(p+1)$-st letters of this factor coincide, because $\ell\ge1$; so $x$ has two equal letters.

Conversely, suppose that $x$ has two equal letters. We claim that among the first $\min(|x|,3)$ letters of $x$ there are already two equal letters. If $|x|\le2$ this is clear. If $|x|\ge3$, the first three letters are binary, so two of them coincide; the corresponding positions differ by $1$ or $2$. Let $d\in\{1,2\}$ be that distance. The factor of $x$ of length $d+1$ that spans these two positions has period $d$, and its exponent is

$$\frac{d+1}{d}=1+\frac1d\ge1+\frac12=\frac32\ge\alpha .$$

Hence $x$ contains an $\alpha$-power. (When $|x|=2$ and the two letters coincide, $x$ itself is a square, of exponent $2\ge\alpha$.) ∎

Combining Lemmas 5.2 and 5.3, the pattern set $\{XX,XYX\}$ characterises $H_\alpha$ for every $\alpha$ with $1<\alpha\le\frac32$.

We turn to the range $\frac32<\alpha<2$. Here the relevant pattern is the single pattern $XX$, whose matches are exactly the words containing a square, i.e. a factor $ww$ with $w$ non-empty. The key arithmetic fact is that every sufficiently long binary word contains a square.

**Lemma 5.4**. *Every binary word of length at least $4$ contains a square factor.*

*Proof.* Let $c_1c_2c_3c_4$ be the first four letters. If $c_1=c_2$, or $c_2=c_3$, or $c_3=c_4$, then two equal adjacent letters form a square $c_ic_i$. Otherwise all adjacent pairs are different, so $c_2\ne c_1$ and hence $c_2=1-c_1$; similarly $c_3=1-c_2=c_1$ and $c_4=1-c_3=1-c_1=c_2$. Thus the first four letters are $c_1c_2c_1c_2$, a square of period $2$. ∎

**Lemma 5.5**. *Let $\frac32<\alpha<2$. A binary word $x$ lies in $H_\alpha$ if and only if it contains a square factor.*

*Proof.* If $x$ contains a square $ww$ with $w$ non-empty, then that factor has period $|w|$ and exponent $2\ge\alpha$, so $x\in H_\alpha$.

Conversely, suppose that $x\in H_\alpha$, and let $y$ be an $\alpha$-power factor of $x$, of length $p+\ell\ge\alpha p$, with period $p$ and $\ell\ge1$. If $p=1$, then $y$ has period $1$ and length $1+\ell\ge2$, so it contains two equal adjacent letters, i.e. a square. If $p\ge2$, then

$$p+\ell\ge\alpha p>\frac32p\ge3,$$

so the factor $y$ has length at least $4$ (it is an integer). By Lemma 5.4, $y$ contains a square factor, and this factor is also a factor of $x$. Hence $x$ contains a square. ∎

By Lemma 5.5, the single pattern $XX$ characterises $H_\alpha$ for every $\alpha$ with $\frac32<\alpha<2$.

At the endpoint $\alpha=\frac32$ the two ranges meet, and the pattern $XX$ alone is no longer sufficient. Indeed the binary word $aba$ has period $2$ and length $3$, hence exponent $\frac32$, so $aba\in H_{3/2}$; but $aba$ contains no square factor (its factors of length $2$ are $ab$ and $ba$, and it has no equal adjacent letters). Thus for $\alpha=\frac32$ one needs the extra pattern $XYX$, and this is exactly what the first range provides. For $\alpha>\frac32$ the word $aba$ is no longer an $\alpha$-power, and the single pattern $XX$ suffices.

Summing up the two ranges, and combining with the negative results of Section 4 for non-integer $\alpha>2$, we obtain the two-letter row of the classification:

**Theorem 5.6**. *Over a two-letter alphabet and for non-integer $\alpha>1$, a set of patterns characterising $H_\alpha$ exists if and only if $1<\alpha<2$. For $1<\alpha\le\frac32$ the two patterns $XX,XYX$ suffice, and for $\frac32<\alpha<2$ the single pattern $XX$ suffices.*

The endpoint $\alpha=2$ is an integer and is excluded from the problem; we note only that the argument of Lemma 5.5 would also cover it, since for $\alpha=2$ the set $H_2$ is exactly the set of words containing a square (equivalently, a factor $y^2$). The contrast here is genuine: by Section 4, for every non-integer $\alpha>2$ and every alphabet of size at least two no pattern set can work.

## 6. Universal, infinite and empty alphabets

The statement of Problem 38 in the Introduction does not explicitly quantify the alphabet over which the word $x$ ranges: the alphabet $\Sigma$ is introduced earlier in Shallit's text as a non-empty finite set of symbols, but the problem itself only speaks of "a word $x$". Two readings are therefore natural, and we have in fact been treating both throughout:

* the **fixed-alphabet reading**, in which the alphabet is fixed and the pattern set may depend on it (Sections 3 and 5);
* the **universal reading**, in which one set $P$ of patterns over a fixed variable alphabet must work simultaneously for every finite alphabet (this section).

We complete the picture for the universal reading, and then dispose of the infinite and empty alphabets.

### 6.1 One pattern set for all finite alphabets

Fix a variable alphabet $\Delta$ and a set $P\subseteq\Delta^*$ of non-empty patterns. Say that $P$ is *universal* for $\alpha$ if for every finite non-empty alphabet $\Sigma$ and every word $x\in\Sigma^*$,

$$x\in H_\alpha\iff\text{some factor of }x\text{ matches some }p\in P.$$

**Theorem 6.1**. *For every non-integer real $\alpha>1$ there is no universal pattern set for $\alpha$.*

The theorem has two independent proofs. The first uses the fixed-alphabet classification established in Sections 3–5; the second is a short and completely elementary construction.

*First proof.* Suppose that $P$ is universal. If $1<\alpha<2$, choose an integer $s\ge3$ with $s>1/(\alpha-1)$, which is possible because $\alpha-1>0$. Then

$$\frac1s<\alpha-1,\qquad\text{that is,}\qquad 1+\frac1s<\alpha .$$

By the classification for alphabets of size at least three (Section 3), no set of patterns characterises $H_\alpha$ over an alphabet with $s$ letters; in particular the universal set $P$ cannot do so, contradicting universality. If on the other hand $\alpha>2$, then $\alpha$ is a non-integer larger than $2$, and Corollary 4.5 shows that no pattern set characterises $H_\alpha$ over a two-letter alphabet; again $P$ cannot be universal. Since every non-integer $\alpha>1$ is either smaller than $2$ or larger than $2$, the claim follows.

*Second proof (direct).* Write $\alpha=k+\beta$ with $k=\lfloor\alpha\rfloor\ge1$ an integer and $0<\beta<1$. Choose an integer $q\ge2$ with $q\ge1/(1-\beta)$; this is possible because $1/(1-\beta)>1$. Then choose an integer $M$ with

$$M>q\qquad\text{and}\qquad M>\frac{q-1}{\beta}.$$

Such an $M$ exists, and it satisfies

$$\frac{q-1}{M}<\beta\le\frac{q-1}{q}.$$

Let $a_1,\dots,a_M$ be distinct letters, put

$$v=a_1a_2\cdots a_{q-1},\qquad u=va_q,$$

and consider the word

$$x=u^kv .$$

The word $x$ is a prefix of $u^\infty$ of length $(k+1)q-1$, so its period-$q$ prefix has exponent

$$\frac{(k+1)q-1}{q}=k+1-\frac1q\ge k+\beta=\alpha,$$

where the inequality is $1/q\le1-\beta$, which follows from $q\ge1/(1-\beta)$. Hence $x\in H_\alpha$.

Now define a morphism $f$ on $\{a_1,\dots,a_M\}$ by

$$f(a_q)=a_qa_{q+1}\cdots a_M,\qquad f(a_i)=a_i\ \text{for }i\ne q,$$

and extend it to words by concatenation; it is non-erasing. Since $f(v)=v$ and $f(u)=f(v)f(a_q)=a_1a_2\cdots a_M$, we have

$$f(x)=f(u)^kf(v)=(a_1a_2\cdots a_M)^k\,v .$$

In this word, any two occurrences of the same letter are at positions whose difference is a multiple of $M$. Consequently, if a factor of $f(x)$ has period $p$ and exponent larger than $1$, then its first and its $(p+1)$-st letters coincide, so $p$ is a multiple of $M$; in particular $p\ge M$. Since every factor of $f(x)$ has length at most $|f(x)|=kM+(q-1)$, the exponent of any such factor is at most

$$\frac{kM+(q-1)}{p}\le\frac{kM+(q-1)}{M}=k+\frac{q-1}{M}<k+\beta=\alpha .$$

Hence $f(x)\notin H_\alpha$.

We now derive the contradiction. If $P$ were universal, it would work in particular over the alphabet $\{a_1,\dots,a_M\}$. Since $x\in H_\alpha$, some pattern $p\in P$ would match a factor of $x$: there would be a non-erasing morphism $h$ with $h(p)$ a factor of $x$. By the closure lemma of Section 2, the composite $f\circ h$ is non-erasing and $(f\circ h)(p)=f(h(p))$ is a factor of $f(x)$, so $f(x)$ would match $p\in P$; but $f(x)\notin H_\alpha$, contradicting the assumed equivalence. Therefore no universal $P$ exists. ∎

The second proof is adapted from Proposition 3.1 of [2]. Note how the alphabet size enters: as $\alpha$ approaches an integer, $\beta\to0$ and the required $M>(q-1)/\beta$ tends to infinity, so any purported universal pattern set would have to work on alphabets of unbounded size. For instance, for $\alpha=\frac{5}{2}$ we have $k=2$, $\beta=\frac12$, $q=2$, $M>2$, and one may take $M=3$; then $x=a_1a_2a_1a_2a_1$ and $f(x)=a_1a_2a_3a_1a_2a_3a_1$, of exponents $\frac52$ and at most $\frac73$ respectively. For $\alpha$ just above $2$, say $\alpha=2+\varepsilon$, one needs $q\ge1/(1-\varepsilon)$ and $M>(q-1)/\varepsilon$, both growing as $\varepsilon\to0$.

### 6.2 Infinite alphabets

Suppose now that the alphabet is infinite. Then the answer is again negative for every non-integer $\alpha>1$.

**Theorem 6.2**. *Let $\alpha>1$ be a non-integer real and let $\Sigma$ be an infinite alphabet. Then no set of patterns characterises $H_\alpha$ over $\Sigma$.*

*Proof.* Suppose that $P$ characterises $H_\alpha$ over an infinite alphabet $X$. We show that $P$ would then be universal for all finite alphabets, contradicting Theorem 6.1.

Let $\Sigma$ be any finite non-empty alphabet and choose an injection $\iota\colon\Sigma\to X$, extended to words letterwise. For a word $x\in\Sigma^*$ we have

$$x\in H_\alpha\iff\iota(x)\in H_\alpha,$$

because $\iota$ preserves lengths and equalities of letters, and an injective map reflects equalities as well: a factor of $x$ of length $p+\ell$ has period $p$ exactly when its image under $\iota$ does.

Matching behaves in the same way. If $x$ matches a pattern $p$ via a non-erasing morphism $h\colon\Delta^*\to\Sigma^*$, then $\iota\circ h$ is a non-erasing morphism $\Delta^*\to X^*$ and $(\iota\circ h)(p)=\iota(h(p))$ is a factor of $\iota(x)$; so $\iota(x)$ matches $p$. Conversely, if $\iota(x)$ matches $p$ via a non-erasing morphism $h'\colon\Delta^*\to X^*$, then $h'(p)$ is a factor of $\iota(x)$, so every letter of $h'(p)$ lies in the image $\iota(\Sigma)$; in particular $h'(d)$ is a word over $\iota(\Sigma)$ for every variable $d$ occurring in $p$. Applying the inverse bijection $\iota^{-1}$ letterwise to each $h'(d)$ gives a non-erasing morphism $h\colon\Delta^*\to\Sigma^*$ with $h(p)=\iota^{-1}(h'(p))$, a factor of $x$; so $x$ matches $p$. Therefore, for every word $x\in\Sigma^*$,

$$x\in H_\alpha\iff\iota(x)\in H_\alpha\iff\iota(x)\text{ matches some }p\in P\iff x\text{ matches some }p\in P .$$

As $\Sigma$ was an arbitrary finite non-empty alphabet, $P$ would be universal, contradicting Theorem 6.1. ∎

### 6.3 The empty alphabet

At the other extreme, the empty alphabet is the one case in which the universal quantifier causes no difficulty.

**Theorem 6.3**. *Let $\Sigma=\varnothing$. Then for every real number $\alpha>1$ the empty set of patterns characterises $H_\alpha$ over $\Sigma$.*

*Proof.* The only word over the empty alphabet is the empty word $\varepsilon$. Every exact $p/q$-power with $p>q\ge1$ has positive length, because it begins with a non-empty word $y$; hence no factor of $\varepsilon$ is such a power, and $\varepsilon\notin H_\alpha$. On the other hand, the empty pattern set has no patterns at all, so no factor of $\varepsilon$ matches a pattern of $P$. Thus both sides of the equivalence are false, and the empty pattern set characterises $H_\alpha$. ∎

### 6.4 Summary of the quantifier readings

Combining Sections 3–6, the answer to Problem 38 is summarised in the following table.

| Quantification over the alphabet | Existence of a characterising pattern set |
|---|---|
| fixed finite alphabet of size $1$ | yes, for every non-integer $\alpha>1$ |
| fixed finite alphabet of size $2$ | iff $1<\alpha<2$ (non-integer $\alpha$) |
| fixed finite alphabet of size $s\ge3$ | iff $1<\alpha\le1+\frac1s$ (non-integer $\alpha$) |
| one set for all finite alphabets | no, for every non-integer $\alpha>1$ |
| infinite alphabet | no, for every non-integer $\alpha>1$ |
| empty alphabet | yes, for every $\alpha>1$ (empty pattern set) |

This is the full content of the classification for non-integer $\alpha>1$: whenever the answer is positive the pattern set can be taken finite — indeed of size at most two — and when it is negative no pattern set, however large and over however large a variable alphabet, can help. The one genuinely quantifier-sensitive phenomenon is Theorem 6.1: pattern sets may exist for every fixed finite alphabet, and yet no single set serves them all.


## 7. Formal verification

All mathematical results of Sections 3–6 have been formalised in Lean 4 on top of Mathlib. The
development is a single file, `formalization/Complete.lean` (88,097 bytes, 1,931 lines), which —
apart from six Mathlib imports — is self-contained: every definition, word, table and finite
certificate appears literally in the source, and every finite check is discharged by kernel
reduction, with no external oracle. The file contains no `sorry`, `admit`, custom `axiom`,
`native_decide`, `opaque` declaration or `unsafe` code. Its elaboration is checked with warnings
treated as errors; the resulting proof term is replayed by two independent kernels (Lean's
`leanchecker` and the separate Rust checker Nanoda); and the archived proof export is reproduced
byte-for-byte from the source.

### 7.1 What is formalised

**The original definition, literally.** The paper concerns the definition of Oberwolfach Report
37/2010: a word $x$ contains an $\alpha$-power if some factor of $x$ has the form $y^{e}t$ with
$e\ge 1$ an integer, $y\neq\varepsilon$, $t$ a prefix of $y$ (possibly empty), $|y^{e}t|>|y|$ and
$|y^{e}t|/|y|\ge\alpha$. This is formalised directly by `SourceAudit.Original`:

$$
\mathrm{Original}_{\alpha}(x)
\;\iff\;
\exists\,u,v,y,t,e,\quad
e>0 \ \land\ y\neq\varepsilon \ \land\ t\preceq y
\ \land\ x=u\,(y^{e}t)\,v
\ \land\ |y|<|y^{e}t|
\ \land\ \alpha\le |y^{e}t|/|y| ,
$$

where $y^{e}$ is `copies y e`, the word $y$ repeated $e$ times. The construction is more
conveniently stated in the equivalent slice language, `Shallit.HasPower α x`:

$$
\exists\,i,p,\ell,\quad
p>0 \ \land\ \ell>0 \ \land\ i+p+\ell\le |x|
\ \land\ x[i,i+\ell)=x[i+p,i+p+\ell)
\ \land\ \alpha p\le p+\ell .
$$

The equivalence is *proved*, not assumed: `SourceAudit.bridge` is the theorem

$$
\forall\alpha\in\mathbb{R}\ \forall x,\qquad
\mathrm{HasPower}_{\alpha}(x)\iff \mathrm{Original}_{\alpha}(x).
$$

Consequently every theorem stated with `HasPower` is a statement about the original definition,
with the non-strict inequality $p/q\ge\alpha$, overlapping occurrences and no minimality condition
on $y$.

**Patterns and matching.** A pattern is a finite word over an arbitrary variable alphabet $D$;
`Shallit.Matches P x` means

$$
\exists\,p\in P,\ \exists\,h:D\to\Sigma^{*},\
\bigl(\forall d,\ h(d)\neq\varepsilon\bigr),\
\exists\,v,w,\quad x=v\,h(p)\,w ,
$$

i.e. some factor of $x$ is the image of a pattern under a non-erasing morphism, with equal
variables receiving equal words. The set $P$ is an arbitrary set of patterns, finite or infinite.
In the positive direction the patterns are required to be non-empty, and at most two are used:
$\{XX,XYX\}$ for $s\ge 3$ (and for $s=2$, $\alpha\le 3/2$), $\{XX\}$ for $s=2$,
$3/2<\alpha<2$, and the single pattern $X^{\lceil\alpha\rceil}$ for $s=1$.

**Theorem inventory.** The following table relates the main Lean names to the content of
Sections 3–6 (all are theorems unless marked "def").

| Lean name | Mathematical content |
|---|---|
| `SourceAudit.Original` (def) | the original $y^{e}t$ definition displayed above |
| `SourceAudit.bridge` | the two definitions are equivalent for all real $\alpha$ and all $x$ |
| `Shallit.HasPower` (def) | two equal length-$\ell$ slices at distance $p$, exponent $\ge\alpha$ |
| `Shallit.Matches` (def) | factor matching under a non-erasing morphism |
| `Shallit.Gap` (def), `Shallit.liftGap` | the gap condition $G_{K}$ and the lifting lemma of Section 3 |
| `Shallit.witnesses`, `Shallit.ternary` | Section 3 construction: for every $2-\frac{1}{27}<\alpha<2$ a ternary $x$ with $\mathrm{HasPower}_{\alpha}(x)$ and $\lnot\mathrm{HasPower}_{\alpha}(F(x))$ |
| `Shallit.above`, `Shallit.no_patterns`, `Shallit.ferudun_window` | negative results for $s\ge3$, $1<\alpha<2$, over arbitrary variable alphabets |
| `Shallit.classification` | the $s\ge3$, $1<\alpha<2$ threshold $\alpha\le1+1/s$ (Section 3) |
| `SourceAudit.exact_classification`, `.exact_negative` | the same $s\ge3$ results stated with `Original` |
| `Circular.Nonintegral`, `Circular.Allowed` (defs) | "not an integer"; the threshold table |
| `Circular.binary`, `Circular.high` | two-letter counterexamples for every non-integer $\alpha>2$, for every alphabet with $\ge2$ letters (Section 4) |
| `Circular.liftGood`, `dense`, `build`, `lower`, `middle`, `upper` | internal machinery of Section 4 ($C_c$ lifting, length constructions, $\beta$-cases) |
| `Circular.small`, `unary`, `two` | positive cases for small alphabets (Section 5) |
| `Circular.fixed_no`, `fixed_finite`, `fixed` | the full fixed-alphabet classification |
| `Circular.universal`, `infinite_no`, `empty_yes` | universal reading, infinite and empty alphabets (Section 6) |

**The main theorem.** The complete fixed-alphabet classification is `Circular.fixed`:

$$
\forall X\,[\mathrm{Fintype}]\ (|X|\ge1)\ \forall\alpha>1\ \text{non-integer}:\quad
\Bigl(\exists P\subseteq\mathcal{W},\ \forall p\in P\ p\neq\varepsilon,\
\forall x\in X^{*},\ \mathrm{Original}_{\alpha}(x)\iff\mathrm{Matches}_{P}(x)\Bigr)
\iff \mathrm{Allowed}(|X|,\alpha),
$$

where $\mathcal{W}$ is the set of words over a fixed three-letter variable alphabet and

$$
\mathrm{Allowed}(s,\alpha)
\;\iff\;
s=1\ \lor\ (s=2\land\alpha<2)\ \lor\ (3\le s\land\alpha\le 1+1/s).
$$

The predicate `Circular.Nonintegral` is exactly "$\alpha$ is not an integer" ($\forall z\in\mathbb{Z}$,
$\alpha\neq z$), and $1<\alpha$ is an explicit hypothesis. The three disjuncts are the three rows
of the table in Section 1, for all non-integer $\alpha>1$ — including $\alpha>2$, handled by
`Circular.high`, and the endpoint $\alpha=1+1/s$, which lies on the positive side. Both directions
are proved: `Circular.fixed_finite` gives explicit finite lists of non-empty patterns, so the
positive direction is constructive, while `Circular.fixed_no` proves the negative direction for an
**arbitrary** variable type $D$ and an **arbitrary** pattern set $P\subseteq D^{*}$ (infinite sets
and empty patterns included):

$$
\lnot\mathrm{Allowed}(|X|,\alpha)\ \Rightarrow\
\forall D\ \forall P\subseteq D^{*},\
\lnot\forall x\in X^{*},\ \mathrm{Original}_{\alpha}(x)\iff\mathrm{Matches}_{P}(x).
$$

Since the negative side quantifies over arbitrary variable alphabets, restricting the positive
existential to a three-variable alphabet loses nothing; the formalisation thus proves the
classification in its strongest form.

**Other alphabet readings.** `Circular.universal` states that no single pattern set works over all
finite alphabets:

$$
\forall D\ \forall P\subseteq D^{*}\ \exists s,\ 3\le s
\ \land\ \lnot\forall x\in(\mathbb{F}_{s})^{*},\
\mathrm{Original}_{\alpha}(x)\iff\mathrm{Matches}_{P}(x),
$$

for every non-integer $\alpha>1$. `Circular.infinite_no` gives the negative answer for any infinite
alphabet, and `Circular.empty_yes` the positive answer for the empty alphabet (the empty pattern
set).

**Provenance.** The `Shallit` namespace of `Complete.lean` (932 lines) is character-identical to the
earlier partial development, which proved only the $s\ge3$, $1<\alpha<2$ fragment; the complete file
adds the `SourceAudit` and `Circular` namespaces. The earlier version is preserved, with its own
verification record, in `archive/v1-partial/`. The earlier audit script
`formalization/StatementAudit.lean` restates `bridge` and the $s\ge3$ classification in the original
formulation; it elaborates cleanly.

### 7.2 How it is checked

The one-command driver is `formalization/verify.ps1`, run under Lean 4.37.0-rc2 with the Mathlib
snapshot recorded in `formalization/environment.txt`. It aborts on the first failure.

1. **Source hash gate.** It computes the SHA-256 of `Complete.lean` and compares it with the pinned
   value `B5755845E9ED7282BF383E71D195525828E6F1E6C3791756D8FBBB52A149C21A`, so any modification
   of the source is detected before elaboration starts.
2. **Forbidden-token scan.** It rejects the source if it contains `sorry`, `admit`, `sorryAx`,
   `native_decide`, `axiom` or `unsafe`. (The independent audit additionally scanned for `opaque`,
   `constant`, `@[implemented_by]`, `@[extern]` and `partial`; none occurs.)
3. **Warnings as errors.** It elaborates the file with `-DwarningAsError=true`.
4. **Axiom audit.** It checks the `#print axioms` reports of all **16** top-level results (five
   inherited from the earlier $s\ge3$ development and eleven new ones). Each report must be exactly
   `'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`. These are Lean/Mathlib's
   three standard axioms; in particular there is neither `sorryAx` nor `Lean.ofReduceBool` (the
   marker of `native_decide`), so the finite certificates are computed by genuine kernel reduction.
5. **Kernel replay.** It replays the archived proof export `complete.ndjson`
   (SHA-256 `9D692116D16767A92FBB4DA4FA28E967E8980BB1E982FD772878B2E8BF6106BA`) with
   `leanchecker --from-export`, which reconstructs every declaration and type-checks it with Lean's
   own kernel; the expected message is `Lean default kernel accepts the solution`.
6. **Independent kernel.** It then checks the same export with **Nanoda**, a separate
   re-implementation of the Lean kernel in Rust, configured with `permitted_axioms` equal to the
   three standard axioms and `unpermitted_axiom_hard_error: true`. The expected message is
   `Checked 10002 declarations with no errors`; the count includes transitive dependencies.
7. **Provenance of the export.** Re-exporting `Complete.lean` with the provided frontend
   (`formalization/Frontend.lean`, elaboration at trust level $0$) reproduces the archived file
   **byte-for-byte**: 50,633,785 bytes with the same SHA-256. The archived proof cannot have come
   from a different source.

The whole pipeline was run from scratch on the release source during the independent audit of 7.4:
it exits with code $0$ after about 85 seconds and ends with `Verified source and all 16 axiom
reports.` followed by `Both proof checkers accepted the export.` The recorded outputs of the
reference run are in `formalization/logs/`.

**Statement fidelity, checked independently.** The audit also inspected the elaborated environment,
confirming that all 16 headline results are `theorem` declarations (not definitions or assumptions)
whose `#check` types are the statements of 7.1; since `SourceAudit.Original` transcribes the
$y^{e}t$ definition and `bridge` is proved, the formal theorems concern the original problem, not a
surrogate.

**Negative and corruption controls.** The pipeline was tested against deliberately broken copies
(the release files themselves were never modified):

- Replacing the proof of `Circular.fixed` by its type in a copy of the export makes Nanoda reject
  the file at a definitional-equality check, with exit code 101 (`logs/negative.log`).
- Tampering with a single finite certificate — one seed word, one interior letter of a substitution
  image, or one decoder-table entry — makes Lean fail at the corresponding `decide` obligation with
  errors of the form `Tactic 'decide' proved that the proposition … is false`; the axiom reports
  then contain `sorryAx`, so the pipeline could not silently accept it. The numerical certificates
  really do take part in kernel reduction.
- The flag `-DwarningAsError=true` was validated independently: a file with a single
  unused-variable warning exits with code $0$ without the flag and with code $1$ with it.

### 7.3 Reproducing the checks

The release requires a Lean **4.37.0-rc2** toolchain with the Mathlib snapshot recorded in
`formalization/environment.txt` (Lean commit `97c12b4b…`, Mathlib commit `9f5e3ee2…`, archive
SHA-256 `255D07C3…`) and the Nanoda binary whose SHA-256 is recorded there. The toolchain is not
redistributed; pass `-LeanRoot <dir>` pointing to a directory whose layout contains `mathlib4/` and
`toolchain/bin/`. From the repository root:

```powershell
# Source checks only: hash gate, forbidden tokens, warnings-as-errors, 16 axiom reports.
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanOnly -LeanRoot C:\path\to\math\lean

# Full check: additionally replay the archived export with leanchecker and Nanoda.
# First download the 50.6 MB release asset complete.ndjson into formalization/.
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanRoot C:\path\to\math\lean

# Optional: re-export from the source and replay the new export (PowerShell >= 7.4).
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -Fresh -LeanRoot C:\path\to\math\lean
```

run prints, among other lines,

```text
Complete.lean SHA256 B5755845E9ED7282BF383E71D195525828E6F1E6C3791756D8FBBB52A149C21A
…
Verified source and all 16 axiom reports.
Export SHA256 9D692116D16767A92FBB4DA4FA28E967E8980BB1E982FD772878B2E8BF6106BA
Lean default kernel accepts the solution
Checked 10002 declarations with no errors
Both proof checkers accepted the export.
```

The three Python scripts `formalization/check_finite.py`, `check_binary.py` and `table_check.py`
reproduce the finite certificates independently of Lean and of each other, using only the Python
standard library: the gap certificates and seed table of Section 3, the local certificates of the
binary substitutions of Section 4, and every numerical table printed in the paper (the last expects
the Chinese write-up in `formalization/` under the name `完整证明.md`, so copy
`paper/shallit-38-zh.md` to `formalization/完整证明.md` before running it). Their outputs agree
line-for-line with the recorded `formalization/logs/finite.log`.

### 7.4 Independent verification for this release

The release was reviewed by five independent verification passes, each of which wrote its own code
and did not reuse the authors' checking scripts; the coordinator additionally re-ran every released
script from scratch. Full reports are in `verification/reports/`, with a consolidated summary in
`verification/`.

| Verification pass | Scope | Outcome |
|---|---|---|
| Core construction | Section 3 (Chinese write-up §§2–5): gap condition, local facts, lifting lemma, seeds, length lemma, covering argument | **PASS.** No FATAL, no GAP. The lifting lemma was checked exhaustively on all **612** words $U$ with $2\le|U|\le18$ satisfying $G_{11}$, with zero counterexamples; local counts $156/69$ and $228/87$ reproduced; the construction rebuilt for 66 sampled $\alpha\in(2-\frac1{27},2)$ and verified by exact rational brute force. |
| Definitions, finite table, threshold | Sections 2 and 3 (Chinese write-up §§1, 6, 7): definitional equivalence, the eight-row obstruction table, and the threshold argument | **PASS.** The two definitions were compared exhaustively (33,856 combinations) and randomly (68,000 combinations) with zero mismatches; all eight rows and their $b$-values recomputed exactly, with the intervals tiling $(4/3,63/32]$; both directions of the threshold verified for $s=3,\dots,12,26$, including the equality endpoint. The Oberwolfach text was retrieved verbatim. |
| Small alphabets, $\alpha>2$, universal reading | Sections 4–6 (Chinese write-up §§8–12) | **PASS.** About **1,037,000 exact-arithmetic assertions, zero failures**, in exact rational arithmetic, plus step-by-step checks of every inequality in the arbitrary-length arguments; all three $\beta$-cases and the universal, infinite and empty alphabet statements verified; the exclusion of integer $\alpha$ confirmed to come from the problem statement. |
| Formalisation | Lean statements, hashes, axioms, replay, provenance, corruption controls | **PASS.** Source and export hashes match; 16/16 axiom reports are the three standard axioms; both kernel checkers accept the export; re-export is byte-identical; controls behave as intended (7.2). No FATAL, no GAP; the formalisation is faithful to the original definition. |
| Literature and priority | Original problem, prior work, citations, novelty boundary | **PASS.** The problem text was obtained verbatim from two independent copies of the Oberwolfach report; the cited prior-work preprint was confirmed real (though unrefereed); no fabricated or misattributed core citation was found. The window construction appears new; the rest is prior (unrefereed) work, and the paper's wording follows this boundary. |

In total, the independent verification recorded roughly **1,037,000 exact-arithmetic assertions**
with zero failures, plus the exhaustive enumerations above. No verifier found a fatal error or
substantial gap; the issues raised concern wording and minor script robustness only. These are
computational checks for this release, not external peer review.

### 7.5 Scope and limitations

- **Faithfulness.** The formal theorems are about the original $y^{e}t$ definition, not a surrogate:
  `SourceAudit.Original` transcribes it and `SourceAudit.bridge` proves the equivalence with the
  slice formulation for all real $\alpha$ and all words. Both readings of the problem — fixed
  alphabet and one pattern set for all finite alphabets — are formalised, as are the infinite and
  empty alphabet edge cases.
- **Trust base.** The result is verified relative to the Lean kernel, Mathlib and the recorded
  toolchain binaries; Nanoda is an independent kernel implementation used as a second checker.
  Toolchain and archive hashes are recorded in `environment.txt` and `SHA256SUMS.txt`, and the exact
  Mathlib commit is recorded for reproducibility. No verification of Mathlib's internals was
  attempted.
- **No priority claim.** Formal verification certifies that the stated theorems are derivable from
  the stated definitions; it says nothing about their novelty. The literature review is a separate,
  non-formal check, and the paper's priority discussion (Section 8) is correspondingly hedged.
- **Integer $\alpha$.** The problem excludes integers, and the formalisation reflects this: the
  hypothesis is exactly `Nonintegral α`, i.e. $\alpha\notin\mathbb{Z}$. (For integer $\alpha$ the
  answer is trivially positive via the single pattern $X^{\alpha}$; this is outside the problem's
  scope.)
- **What is not formalised.** The Lean development does not formalise the discovery of the finite
  certificates, the literature, or any claim about other proofs; it verifies the assertions
  presented in this paper. The three Python programs are independent cross-checks, but the Lean
  development does not read their output — every certificate used in a proof is a literal object in
  `Complete.lean`.
- **Reproducibility caveat.** The `-Fresh` re-export path needs PowerShell ≥ 7.4; the archived
  `complete.ndjson` is a release asset (large files are not stored in the Git history). The default
  replay path needs no network access.


## 8. Discussion: provenance, priority and open questions

### 8.1 The provenance of the classification

Shallit's Problem 38 was posed in the Oberwolfach report [1]; the remark following the problem
credits James Currie and Julien Cassaigne with ideas showing impossibility "for some restricted
ranges of $\alpha$", and states that "some further work is still needed to cover all $\alpha>1$".
We found no write-up of the Currie–Cassaigne arguments, and the negative answer to the universal
reading is short enough to be plausibly folklore.

The fixed-alphabet classification was obtained, up to one explicitly open window, by A. Ferudun in
the unrefereed 2026 preprint [2]. That preprint proves:

- the universal reading is negative for every non-integer $\alpha>1$ (its Theorem 1.2, described
  there as elementary and possibly folklore);
- for a fixed alphabet of $s$ letters: a pattern set exists for every $\alpha$ when $s=1$; exists
  if and only if $\alpha<2$ when $s=2$; and exists if and only if $\alpha\le 1+\frac1s$ when
  $s\ge 3$ and $\alpha\notin(2-2^{-16},2)$ (its Theorem 1.3);
- the remaining window $2-2^{-16}<\alpha<2$ is left open, and its Remark 6.2 reduces closing the
  window, *for the certificates used there*, to an unproved statement about factors of words derived
  from the Thue–Morse word. Remark 6.3 records further computations which would shrink the window to
  $(2-2^{-17},2)$, but the statements of the paper keep the bound $2-2^{-16}$.

The preprint is unrefereed and was produced with AI assistance; its finite certificates were
reproduced by several automated verification runs reported in the preprint itself. We re-derived
every claim we use from the definitions and re-certified the finite data independently (Section 7
and the reports in `verification/`).

### 8.2 The new construction

The contribution of this work begins at the window. We close it with a construction that is
unrelated to the route suggested in [2, Remark 6.2]:

- a **gap condition** $G_K(U)$ on a word $U$, saying that every repetition inside $U^2$ other than
  the full-period repetition has exponent at most $2-\frac1K$;
- **two substitutions**: Leech's classical 13-uniform substitution $L$ [3, 7], and a non-uniform
  substitution $F$ which agrees with $L$ on two letters and whose third image has length 31;
- a **lifting lemma**: $G_{11}(U)\Rightarrow G_{11}(L(U))$ and $G_{11}(U)\Rightarrow G_{27}(F(U))$.
  The factor $27/11$ costs exactly the average expansion deficit caused by deleting one letter from
  the second copy of $U$: the deleted letter is a 2, which $F$ expands to 31 letters, while the
  average expansion of a letter under $F\circ L$ is at most 20;
- a **length induction** producing, for every real $\alpha\in(2-\frac1{27},2)$, a word
  $U=L(V)$ with $N=|U|$ satisfying $N(2-\alpha)>1$ and $|F(U)|(2-\alpha)\le 30$;
- the **counterexample word** $x=UW=W2W$, which has period $N$ and exponent $2-\frac1N>\alpha$,
  while $F(x)$ — the word $F(U)^2$ with 31 letters deleted from the end — has no $\alpha$-power:
  every repetition in $F(x)$ either has full period $|F(U)|$, and is shortened by the deleted 31
  letters, or a period $p\ne|F(U)|$, and is controlled by $G_{27}(F(U))$.

The construction covers all of $(2-\frac1{27},2)$, hence in particular the entire window
$(2-2^{-16},2)$, and it does so without any lower bound on the distance of $\alpha$ to 2. The finite
certificates of [2, Proposition 6.1] bridge the remaining range $(4/3,63/32]$; since
$63/32>2-\frac1{27}$, the two ranges overlap and the whole interval $(4/3,2)$ is covered. The
elementary arguments of Section 5 finish the range $(1,1+\frac1s]$.

### 8.3 Priority and novelty: what we do and do not claim

The classification proved in this paper is the union of

1. results already present in the unrefereed preprint [2] (the universal reading; the fixed-alphabet
   cases $s=1$, $s=2$; the case $\alpha>1+\frac1s$ including all non-integer $\alpha>2$; the range
   $\alpha\le 2-2^{-16}$ for $s\ge3$ — the last via the finite certificates of [2, Proposition 6.1],
   which we re-certify);
2. elementary arguments that are classical or folklore (the positive direction via the two patterns
   $XX$ and $XYX$ for $\alpha\le1+\frac1s$; the binary cases; the universal embedding argument);
3. **the new window proof and its formalisation** (Sections 3–4 here), together with the complete
   self-contained assembly and the independent verification.

We therefore claim:

- **new**: the infinite construction of Section 3 and the lifting lemma, which fill the window
  $(2-2^{-16},2)$ left open in [2] — in fact the whole interval $(2-\frac1{27},2)$;
- **new**: a complete, self-contained proof of every case from the definitions, including both
  readings of the alphabet quantifier;
- **new**: the Lean 4 formalisation of the classification, and the independent verification
  reported in this repository;
- **not new**: the universal-reading negative answer, the fixed-alphabet classification outside the
  window, the finite certificates bridging $(4/3,63/32]$, the binary constructions for
  $\alpha>2$ (adapted from [2, Sections 3–5]), and the use of Leech's substitution (classical).

We do **not** claim to have been the first to solve Shallit's Problem 38. In the universal reading
the problem was already answered negatively in [2]; in the fixed-alphabet reading the classification
was complete except for the window, which this work fills. The honest description of the present
contribution is: *a complete, machine-verified proof of the last open window of the fixed-alphabet
classification, together with a complete exposition and formalisation of the resulting
classification.*

The usual caveats apply. Priority cannot be certified by a literature search. As of 12 December 2026
we found no other public proof of the window, and exact-string searches for the new constructions
(the 31-letter third image, the constant $2-\frac1{27}$, the binary substitution
$\sigma(1)=100100110110$) returned nothing; but the recent literature in this area includes many
unrefereed, AI-assisted preprints, and "not found" is not a proof of absence.

### 8.4 Other readings, and the meaning of the table

The original problem does not say whether one pattern set must serve all finite alphabets or may
depend on a fixed alphabet. Both readings are answered here, and they behave differently: in the
universal reading the answer is negative for every non-integer $\alpha>1$, while for a fixed
alphabet of $s\ge3$ letters the answer is positive exactly up to $\alpha=1+\frac1s$. In particular,
the threshold $1+\frac1s$ is the precise point where the size of the alphabet starts to matter, and
the two readings agree only in the sense that a positive answer for a fixed alphabet never upgrades
to the universal reading when $s\ge3$ and $\alpha>1+\frac1s$.

Several boundary cases are settled as part of the classification: the threshold case
$\alpha=1+\frac1s$ is on the positive side; non-integer $\alpha>2$ is impossible for every fixed
alphabet with at least two letters; the one-letter alphabet is always positive; the empty alphabet
is trivial; the infinite alphabet is negative exactly as in the universal reading. Integer
exponents are excluded by the problem statement — for an integer $\alpha=k$ the single pattern
$X^k$ characterises the words containing a $k$-th power, so the answer would be trivially positive
in every reading.

### 8.5 Open questions

The classification leaves a few natural questions untouched.

1. **Minimal number of patterns.** Every positive case in the table uses at most two patterns. In
   the cases where the answer is positive, are two patterns sometimes necessary? For
   $1<\alpha\le1+\frac1s$ the words with a repeated letter are characterised by $\{XX,XYX\}$,
   and neither pattern alone suffices for $s\ge2$: the word $010$ has a repeated letter but no
   square, and the word $00$ has no factor of the form $XYX$. So at least two patterns are
   necessary at $\alpha=1+\frac1s$ (indeed for all $\alpha\le1+\frac1s$); for
   $3/2<\alpha<2$ on two letters one pattern $XX$ suffices. It would be interesting to determine
   the exact minimum in every remaining case.
2. **Other exponents.** The problem excludes integer $\alpha$, where the answer is trivially
   positive. For non-integer $\alpha$ the classification is complete. Nothing here addresses the
   finer quantitative question of how the size, or the number, of patterns must grow if one insists
   on patterns of bounded length or on a finite pattern set.
3. **Formalisation scope.** The Lean development formalises the classification and the
   counterexamples, but not the literature discussion; formalising Ferudun's Thue–Morse-based
   results inside the same framework would give a fully self-contained formal account of the entire
   state of the art.


## References

[1] J. Shallit, *On patterns and pattern avoidance*, in: Mini-Workshop: Combinatorics on Words, Oberwolfach Reports **7** (2010), no. 3, Report No. 37/2010, pp. 2195–2244; extended abstract pp. 2230–2236, Problem 38 on p. 2231. DOI: [10.4171/OWR/2010/37](https://doi.org/10.4171/OWR/2010/37). Open-access PDF: [publications.mfo.de/bitstream/handle/mfo/3196/OWR_2010_37.pdf](https://publications.mfo.de/bitstream/handle/mfo/3196/OWR_2010_37.pdf?sequence=1).

[2] A. Ferudun, *When Can Patterns Characterise Fractional Powers? On a Question of Shallit*, EulerSolve Research Papers, OWR-4425-012, 20 October 2026, 12 pp. **Unrefereed preprint** (AI-assisted; no peer review). DOI: [10.5281/zenodo.23486814](https://doi.org/10.5281/zenodo.23486814). Paper page: [eulersolve.org/papers/owr-4425-012/](https://eulersolve.org/papers/owr-4425-012/); archived copy: [zenodo.org/records/23486814](https://zenodo.org/records/23486814).

[3] J. Leech, *A problem on strings of beads*, The Mathematical Gazette **41** (1957), no. 338, item 2726, pp. 277–278. DOI: [10.2307/3610126](https://doi.org/10.2307/3610126) (publisher DOI: [10.1017/S0025557200236115](https://doi.org/10.1017/S0025557200236115)).

[4] A. Thue, *Über unendliche Zeichenreihen*, Norske Videnskabers Selskabs Skrifter, I. Matematisk-Naturvidenskabelig Klasse, Christiania (1906), pp. 1–22.

[5] A. Thue, *Über die gegenseitige Lage gleicher Teile gewisser Zeichenreihen*, Norske Videnskabers Selskabs Skrifter, I. Matematisk-Naturvidenskabelig Klasse, Christiania (1912), pp. 1–67.

[6] J. Berstel (trans.), *Axel Thue's papers on repetitions in words: a translation*, Publications du Laboratoire de Combinatoire et d'Informatique Mathématique (LaCIM), vol. 20, Université du Québec à Montréal, February 1995. URL: [www-igm.univ-mlv.fr/~berstel/Articles/1994ThueTranslation.pdf](http://www-igm.univ-mlv.fr/~berstel/Articles/1994ThueTranslation.pdf).

[7] OEIS Foundation Inc., entry A337005, *Leech's order 13 uniform cyclic squarefree word*, The On-Line Encyclopedia of Integer Sequences (contributed by K. Ryde, 2020). URL: [oeis.org/A337005](https://oeis.org/A337005).

[8] J. Shallit, *The logical approach to automatic sequences. Part 3: Proving claims about automatic sequences with Walnut*, lecture slides, School of Computer Science, University of Waterloo. URL: [cs.uwaterloo.ca/~shallit/Talks/linz3b.pdf](https://cs.uwaterloo.ca/~shallit/Talks/linz3b.pdf).

[9] F. Dejean, *Sur un théorème de Thue*, Journal of Combinatorial Theory, Series A **13** (1972), no. 1, pp. 90–99. DOI: [10.1016/0097-3165(72)90011-8](https://doi.org/10.1016/0097-3165(72)90011-8).

[10] L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in: A. Platzer and G. Sutcliffe (eds.), Automated Deduction – CADE 28, Lecture Notes in Computer Science **12699**, Springer, 2021, pp. 625–635. DOI: [10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).

[11] The Mathlib Community, *The Lean mathematical library*, in: Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, pp. 367–381. DOI: [10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).

### Notes on the sources

- **[1]** The report was published as *Oberwolfach Reports* vol. 7, no. 3 (2010); the issue appeared online on 2 March 2011 (DOI 10.4171/OWR/2010/37; MFO DOI 10.14760/OWR-2010-37). Shallit's extended abstract runs from p. 2230 to p. 2236; the quoted Problem 38 and the remark following it are on p. 2231. The quotations in Sections 1–2 were taken from the publisher's open PDF, which was retrieved and cross-checked against the MFO copy in December 2026.
- **[2]** This is a preprint posted on Zenodo, not a peer-reviewed publication; its own text describes it as an unrefereed note, and any statement of priority in the present paper is made with that status in mind. Its Theorem 1.2, Theorem 1.3 and Remark 6.2 are quoted or paraphrased in Sections 1, 3 and 8; the finite certificates bridging $(4/3,63/32]$ and the binary construction for $\alpha>2$ are adapted from its Propositions 6.1, 4.3 and 5.6. The proofs given in the present paper are self-contained and the finite data were re-verified independently; no theorem of [2] is used as a hypothesis.
- **[3], [4], [5], [6], [9]** The classical background on repetitions: Leech's $13$-uniform square-free substitution, Thue's two papers on repetitions, Berstel's English translation of them, and Dejean's determination of the ternary repetition threshold. [7] records the Leech substitution explicitly (with the same three images), and [8] records the value $15/8$ of the critical exponent of its fixed point.
- **[10], [11]** The proof assistant and mathematical library used in the formalisation of Section 7. The two independent proof checkers used for the archived proof export (`leanchecker` and Nanoda) are part of, or documented in, the repository's `verification/` folder rather than in the bibliography.
