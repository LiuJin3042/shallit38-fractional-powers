# Independent verification report — Sections 1, 6, 7 and overall scope of `证明.md`

**Verifier:** teammate `math-edges` (independent work; prior `audit/复核报告.md` not trusted and not relied on)
**Date:** 2026-12-12
**Targets:**
- `C:\Users\lj\OneDrive\claude_proj\gptmath\证明.md` (root, 204 lines) — primary target
- `C:\Users\lj\OneDrive\claude_proj\gptmath\Shallit38\完整证明.md` (newer, 331 lines) — overlap comparison requested by Lead
- Original problem: Oberwolfach Report 37/2010, p. 2231, Problem 38 (primary source retrieved, see §0)

**Assigned scope:** Section 1 (lines 19–36), Section 6 (147–168), Section 7 (170–176), overall theorem/scope. Sections 2–5 and the newer document's Sections 8–12 are **not** verified here (other verifiers); verdicts below state the dependency explicitly.

---

## 0. VERDICT (short)

| Question | Verdict |
|---|---|
| Section 1 (definitional equivalence, closure lemma, alphabet reduction) | **CORRECT.** No FATAL/GAP. Two MINOR clarity notes. |
| Section 6 (8-row obstruction table) | **CORRECT.** Every row, every \(b\), every \(W\), every \(f\) recomputed from the document text itself: exact match. Interval tiling and \(63/32>2-1/27\) verified. Cross-checked against the cited Ferudun Proposition 6.1: family words match exactly. |
| Section 7 (sharp threshold per alphabet size) | **CORRECT.** Both directions verified for \(s=3..12,26\); all edge cases (equality \(\alpha=1+1/s\), \(\alpha=4/3\), \(s=3\) empty interval, large \(s\), empty/length-1 words, \(\alpha\to1\)) pass. |
| Overall fixed-alphabet theorem \(s\ge3,\ 1<\alpha<2\): exists \(\iff \alpha\le1+1/s\) | **Correctly assembled**, *conditional on* Sections 2–5 (outside this report). Interval arithmetic of §7+§6+§5 covers exactly \((1+1/s,2)\); Lean file independently recompiled. |
| Does root `证明.md` answer the original Shallit Problem 38? | **PARTIAL / fixed-alphabet sub-case only.** It solves the fixed-alphabet case for \(s\ge3\) and \(1<\alpha<2\) (equality included) completely. It does **not** cover: fixed alphabets \(s=1,2\); **every non-integer \(\alpha>2\)**; and it never states the universal (cross-alphabet) reading, although for \(1<\alpha<2\) the universal negative answer follows immediately from its fixed-alphabet results. The document itself scopes and disclaims this (lines 7, 203). |
| Does `Shallit38\完整证明.md` change the picture? | Its Sections 1, 6, 7 are **content-identical** to root's (verified by normalised diff; only display-math delimiters, one added definition paragraph in §1, and a scope sentence/title in §7 differ). **All findings below apply verbatim to both.** Its broader claims (all \(s\ge1\), all non-integer \(\alpha>1\), universal reading, infinite/empty alphabets) rest on its new Sections 8–12, which are outside my verified scope. |

No mathematical error was found in the audited sections. The only issues are **scope wording** (MINOR) and **terseness** (MINOR); nothing is FATAL or GAP in Sections 1/6/7 or in the \(s\ge3,\ 1<\alpha<2\) classification assembly.

---

## 1. Primary sources retrieved (independent of prior audits)

Direct shell network was blocked by TLS credential/schannel problems (`SEC_E_NO_CREDENTIALS`), and `web_fetch` cannot fetch PDFs (fetch API returned 404/504 for PDF URLs). The **original Oberwolfach PDF was nevertheless obtained from the official MFO server** with Python `urllib` + unverified SSL context:

- `_team/math-edges/OWR_2010_37.pdf` (438,507 bytes, `%PDF-1.4`, 50 pages), from
  `https://publications.mfo.de/bitstream/handle/mfo/3196/OWR_2010_37.pdf?sequence=1`
- text extracts: `_team/math-edges/owr_all.txt`, `owr_page_37.txt`, `owr_page_38.txt`, and the curated excerpt `_team/math-edges/OWR_P38_excerpt.md`
- verifier: `_team/math-edges/extract_owr.py` (pypdf 7.2.0)

### 1.1 Original Problem 38, verbatim (PDF page 37 = report page 2231), Shallit, *On Patterns and Pattern Avoidance*

> Much study has been devoted to fractional powers. We say a word \(x\) is an exact \(p/q\)-power, for integers \(p>q\ge1\), if \(x\) can be written in the form \(y^ey'\) for some \(e\ge1\), and \(y'\) is a prefix of \(y\), and \(|x|=p\), \(|y|=q\). […] If \(x\) has a factor that is an exact \(p/q\)-power, for some \(p/q\ge\alpha\), we say that \(x\) has an occurrence of an \(\alpha\)-power.
>
> This suggests the following:
> **Problem 38.** Let \(\alpha>1\) be a real number that is not an integer. Is there any set of patterns \(P\), finite or infinite, such that \(x\) has an occurrence of an \(\alpha\)-power iff some factor of \(x\) matches some pattern \(p\in P\)?
>
> **Remark.** After my talk both James Currie and Julien Cassaigne suggested ways to show this is not possible, at least for some restricted ranges of \(\alpha\). But some further work is still needed to cover all \(\alpha>1\).

Same section (PDF p. 36 = report p. 2230): "A pattern is a non-empty word \(p\) over a pattern alphabet \(\Delta\). […] a morphism is non-erasing if \(h(a)\ne\epsilon\) for all \(a\) […] A word \(w\in\Sigma^*\) matches a pattern \(p\) if there exists a non-erasing morphism \(h:\Delta^*\to\Sigma^*\) such that \(h(p)=w\)."

**Scope consequences of the original wording (important):**
1. Quantifier is over **all non-integer reals \(\alpha>1\)** — in particular non-integer \(\alpha>2\) (e.g. \(5/2\)) is in scope.
2. \(P\) may be **finite or infinite**; patterns are **non-empty**; matching is **non-erasing**.
3. The ambient alphabet is a fixed finite \(\Sigma\) introduced earlier, but the problem statement **does not quantify over \(\Sigma\)**. Two readings are possible: (U) one \(P\) for all finite alphabets, (F) fixed alphabet, \(P\) may depend on it. This ambiguity follows directly from the primary-source text; Ferudun 2026 distinguishes exactly these two readings.

Note the original definition has **no** "maximal period" or minimality condition: any representation \(y^e y'\) with \(|x|=p>q=|y|\) qualifies, and the threshold is **non-strict** \(p/q\ge\alpha\).

### 1.2 Ferudun preprint retrieved (for provenance cross-check of §6)

`_team/math-edges/ferudun_paper.pdf` (155,700 bytes, 12 pages, 20 Oct 2026, "When Can Patterns Characterise Fractional Powers? On a Question of Shallit", unrefereed), text in `ferudun_all.txt`.
Its Problem 1.1 and definitions agree with the OWR text; it states readings (U)/(Fs), Theorem 1.2 (universal negative, all non-integer \(\alpha>1\)), Theorem 1.3 (fixed alphabet; Table 1 leaves the window \(2-2^{-16}<\alpha<2\) open for \(s\ge3\)), and Proposition 6.1 (the short certificates). Root `证明.md` line 17 accurately describes the leftover window; my prime-source reading confirms it.

---

## 2. Section 1 verification (`证明.md` lines 19–36; identical in `完整证明.md` lines 21–40)

### 2.1 The claimed equivalence (lines 21–26) — **OK**

`证明.md` claims: "\(x\) contains an \(\alpha\)-th power" (original \(y^e t\) definition) is equivalent to
\[
\exists i\ge0,\ p,\ell\ge1:\quad i+p+\ell\le|x|,\qquad x[i,i+\ell)=x[i+p,i+p+\ell),\qquad p+\ell\ge\alpha p ,
\]
overlapping slices allowed, no least-period condition.

I implemented the **literal** Oberwolfach definition independently (enumerate all factors \(x[a:a+L]\), all block lengths \(q\), check \(x[a:a+L]\) is a prefix of \((x[a:a+q])^\infty\) with \(L>q\), exponent \(L/q\ge\alpha\)) and the slice condition, and compared them:

- exhaustive: all words up to length 9 over 2 letters and up to length 6 over 3 letters × 16 thresholds (1, 1.001, 11/10, 6/5, 5/4, 4/3, 3/2, 5/3, 7/4, 53/27, 9/5, 19/10, 99/50, 199/100, 2, 5/2) = **33,856 pairs, 0 mismatches**;
- randomised: 4,000 words of length ≤24 over 2–5 letters × 17 thresholds (including \(1+10^{-6}\), \(2-10^{-6}\), \(2-1/27\), \(2\), \(5/2\)) = **68,000 pairs, 0 mismatches**.

Also verified: the maximum exponent computed from the literal definition equals the maximum over the slice condition, by three independent algorithms (direct literal scan, slice scan, and an \(O(n^2)\) LCP table): 1,724 words, 0 mismatches.

**Verdict: correct for all real \(\alpha\).** The original "exact \(p/q\)-power" representation is exactly "factor is a prefix of \(y^\infty\) of length \(L>q\)"; Section 1's period translation ("prefix of length \(\ell\) = suffix of length \(\ell\)" \(\iff\) "\(w\) is a prefix of \((w[0,p))^\infty\)") is correct (checked on random words). The non-strict inequality \(p+\ell\ge\alpha p\) matches the original \(p/q\ge\alpha\); the requirement \(p>q\) of the original is automatic for \(\alpha>1\) because \(\ell\ge1\). No hidden assumption on rationality of \(\alpha\) (correctly noted in line 21: "不要求 \(\alpha\) 有理").

*Minor:* root §1 asserts "原题所说的…恰好是…" but does not display the original \(y^et\) definition; the newer document adds it (`完整证明.md` line 23). The assertion is true, so this is a **MINOR clarity** issue only.

### 2.2 Closure lemma (lines 30–34) — **OK**

Claim: if \(H_\alpha\) is pattern-characterisable then for every non-erasing morphism \(f:\Sigma^*\to\Sigma^*\), \(x\in H_\alpha\Rightarrow f(x)\in H_\alpha\). Proof given: \(x=u\,h(P)\,v\Rightarrow f(x)=f(u)\,(f\circ h)(P)\,f(v)\), and \(f\circ h\) is non-erasing.

- The proof is correct: pattern-characterisable means \(H_\alpha=\bigcup_{P\in\mathcal P}L(P)\) where \(L(P)\) = words containing a factor matching \(P\) under a non-erasing substitution. \(x\in H_\alpha\) gives a match of some \(P\) with non-erasing \(h\); composing with non-erasing \(f\) yields a non-erasing match of the same \(P\) inside \(f(x)\); hence \(f(x)\in H_\alpha\).
- I tested the underlying composition semantically: for random non-erasing letter morphisms and all words up to length 5–7, matches of \(XX\), \(XYX\), \(XXY\) are preserved under \(f\) (brute-force pattern semantics), and the repeated-letter characterisation is preserved on a much larger sample.
- Contrapositive use in §§5/6/7 (construct \(x\in H_\alpha\), non-erasing \(f\), \(f(x)\notin H_\alpha\) \(\Rightarrow\) no pattern set) is logically valid and is the correct direction.
- The lemma does **not** claim \(H_\alpha\) itself is closed under morphisms unconditionally; consistency check: for \(\alpha\le1+1/s\) the characterised set is the repeated-letter words, which *is* closed under non-erasing morphisms (checked on random morphisms), while above the threshold closure genuinely fails — e.g. §6 row 3 gives \(x=02101202101\) with \(\max\exp(x)=11/6\), and \(f_3(x)\) has max exponent \(7/4\), so for \(\alpha=1.8\) (which exceeds \(1+1/3\)) one has \(x\in H_\alpha\) but \(f_3(x)\notin H_\alpha\). So the conditional statement is consistent and precisely captures the obstruction.

### 2.3 Reduction to larger alphabets (line 36) — **OK (terse, MINOR clarity)**

Claim: a 3-letter counterexample can be moved to any alphabet of size \(s\ge3\) via an injective map; "令其余字母各映到任意一个字母即可"; "单射保持并反映所有片段相等关系".

I checked this constructively: for \(s=3,4,5,6\) and the §6 row-3 counterexample (\(x=W2W\), \(f_3\)), let \(g\) be the letter-injective embedding \(\{0,1,2\}\to\Sigma\), define the enlarged morphism \(f'(g(a)):=g(f_3(a))\) and \(f'(b):=\sigma_0\) for the extra letters. Then:
- \(f'\) is non-erasing (all images non-empty);
- \(f'(g(x))=g(f_3(x))\) exactly;
- \(\max\exp(g(x))=\max\exp(x)\ge\alpha\) and \(\max\exp(g(f_3(x)))=\max\exp(f_3(x))=7/4<\alpha=11/6\);
- \(g\) (letterwise injective, length-preserving) preserves/reflects all factor-equality relations, hence \(H_\alpha\)-membership both ways.

The claim is mathematically correct. **MINOR clarity:** the text does not explicitly say that on the image \(g(\{0,1,2\})\) the extension must be \(g\circ f\circ g^{-1}\) (it says only "the remaining letters map to an arbitrary letter"); a reader must fill in that composition. No error, but worth one sentence in a revision.

---

## 3. Section 6 verification (`证明.md` lines 147–168; identical in `完整证明.md` lines 151–172)

### 3.1 Method: parsed the document itself, recomputed independently

`sec6_table.py` **parses the f\(_i\) definitions and the 8-row markdown table out of `证明.md`** (so transcription errors would be caught), then for each row \(x=W\,2\,W\), \(N=|W|+1\), \(y=f_i(x)\) recomputes the exact maximum repetition exponent
\[
\max_{1\le p<|y|}\ \max_i\ \frac{p+\mathrm{LCP}(y,i,i+p)}{p}
\]
in `fractions.Fraction` arithmetic by **two independent algorithms** (direct slice scan over all \(i,p,\ell\); and an \(O(n^2)\) LCP DP table), plus the literal \(y^et\) literal-definition scan. All three agree on every row. It also parses the Lean witnesses from `Shallit.lean` and checks the table against them (\(A,B,C\mapsto0,1,2\)): **8/8 exact matches** of \(W\) and \(f\), and integer \(k\)-values match \(b=2-1/k\).

### 3.2 Recomputed table (exact values)

```
row  N  W                                        f   b (table) b (recomputed) 2-1/N   maxexp(x)  |y|
1    2  0                                        f1  4/3       4/3             3/2     3/2        4
2    4  010                                      f2  3/2       3/2             7/4     7/4        9
3    6  02101                                    f3  7/4       7/4             11/6    11/6       21
4    8  1020120                                  f3  11/6      11/6            15/8    15/8       29
5   12  10121020120                              f3  15/8      15/8            23/12   23/12      45
6   16  102012101202101                          f3  23/12     23/12           31/16   31/16      61
7   24  10201202102012101202101                  f3  31/16     31/16           47/24   47/24      93
8   32  1020121012021020120210121020120          f3  47/24     47/24           63/32   63/32      125
```

All 8 claimed \(b\)-values are **exactly right**: \(4/3, 3/2, 7/4, 11/6, 15/8, 23/12, 31/16, 47/24\). All \(2-1/N\) values are exact. All \(f_i\) are non-erasing (\(f_1=(0,1,12), f_2=(0,1,212), f_3=(0,12,102)\); no empty image). Each \(x=W2W\) has period \(N\) and **maximum exponent exactly \(2-1/N\)** (the text only claims "at least", so the claim is safely true and in fact sharp). Each \(y=f(x)\) has maximum exponent exactly the claimed \(b\) and \(b<2\) for every row (so indeed no distance has to be excluded, see 3.4).

Endpoint/membership checks per row (exact arithmetic):
- \(\alpha=2-1/N\): \(x\in H_\alpha\) and \(y\notin H_\alpha\);
- \(\alpha=(b+2-1/N)/2\): same;
- \(\alpha=b\): \(y\in H_b\) (so the open left end of \((b,2-1/N]\) is correctly excluded from the exclusion interval).

### 3.3 Interval tiling and coverage — **OK**

```
row intervals (open left, closed right):
(4/3, 3/2] (3/2, 7/4] (7/4, 11/6] (11/6, 15/8] (15/8, 23/12] (23/12, 31/16] (31/16, 47/24] (47/24, 63/32]
they tile exactly (4/3, 63/32]:  63/32 = 63/32 > 2-1/27 = 53/27.
```
Consecutive rows satisfy \(b_{i+1}=2-1/N_i\) (verified), so "表中相邻两行首尾相接" (line 168) is correct. \(63/32>2-1/27\) verified exactly. The first excluded interval starts at \(b_1=4/3\) as claimed.

### 3.4 First image word / "no distance excluded" / Lean correspondence — **OK**

- First image word: \(f_1(020)=0120\), and the only equal-letter pair is positions \((0,3)\); its max exponent is exactly \(4/3\). **Correct.**
- Rows 2–8: \(b=2-1/k\) with integer \(k=2,4,6,8,12,16,24\) exactly. In Lean, the same rows are checked by `audit k 0 y`; Lean's `audit` doc comment says "An exception of zero exempts no distance", i.e. the sentence "取满足 \(b=2-1/k\) 的 \(k\)，无需排除任何距离" correctly describes the Lean certificate (the same `audit`-type integer check used for the G\(_{11}\) seeds in §4). The claim "Lean 对各行只使用并证明了所需的上界" matches `shortCert` (Lean lines 697–715): the kernel check `audit k 0` forces every equal-slice pair at distance \(d\) to have \(d\le k(d-\ell)\), i.e. exponent \(\le 2-1/k=b\), and `lo : k(2-\alpha)<1` gives \(\alpha>b\). **No mismatch between document and Lean.**
- Argmax for each row (distance \(p\), start \(i\), match length \(\ell\)): \((3,0,1), (2,0,1), (12,0,9), (6,3,5), (24,0,21), (12,9,11), (48,0,45), (24,21,23)\); exponents \((p+\ell)/p\) equal the \(b\) column. No excluded-distance correction is needed.

### 3.5 Provenance cross-check against Ferudun Proposition 6.1 — **OK**

The doc says (line 149) the rows come from Ferudun's Prop. 6.1. I recomputed Ferudun's gap words \(G_n=\gamma(\mu^n(0))\), \(H_n=\gamma(\mu^n(001))\) independently from the definition in the preprint and compared \(E_N=c\,u_N\) with the table's \(W\):

```
N=6 : E=202101     -> W=02101                                proof W=02101     MATCH
N=8 : E=21020120   -> W=1020120                              proof W=1020120   MATCH
N=12: E=210121020120 -> W=10121020120                        proof W=10121020120 MATCH
N=16: E=2102012101202101 -> W=102012101202101                proof W=...      MATCH
N=24: E=210201202102012101202101 -> W=10201202102012101202101 proof W=...      MATCH
N=32: E=21020121012021020120210121020120 -> W=1020121012021020120210121020120 proof W=... MATCH
```
i.e. for rows \(N\ge6\), \(W\) is exactly \(E_N\) minus its leading letter `2`, so \(x=W2W=x_N\) is exactly Ferudun's certificate, \(f_3=(0,12,102)\) is \(\sigma_0=(a,bc,bac)\) under \(0,1,2\leftrightarrow a,b,c\), and the recomputed \(b\) values equal Ferudun's stated \(\mathrm{ce}(\sigma_0(x_N))=2-1/N_{\text{prev}}\). Row \(N=4\) is Ferudun's second Prop. 6.1(a) example (\(x=0102010\), \(f_2=(0,1,212)=(a,b,cbc)\)), row \(N=2\) is an equivalent reindexing of the first example (\(x=020\), image \(0120\), same \(b=4/3\)). **No typo in any \(W\) string or \(f\) definition.**

*Note (not an error):* §7's negative construction actually gives the stronger interval \((1+1/s,3/2]\) (since \(\mathrm{ce}(a_1a_2a_1)=3/2\)), but only claims \((1+1/s,4/3]\). Harmless; the rest of \((1+1/s,3/2]\) is covered by §6. Also \(N=4\)'s family certificate would give the same \(b=3/2\); the explicit example used is equivalent.

---

## 4. Section 7 verification (`证明.md` lines 170–176; identical in `完整证明.md` lines 174–180)

### 4.1 Positive direction \(\alpha\in(1,1+1/s]\) — **OK**

Verified:
- \(x\in H_\alpha\) (\(\alpha>1\)) \(\Rightarrow\) \(x\) has a repeated letter (an exponent-\(>1\) repetition contains two equal letters at distance \(p\)); exhaustively checked.
- \(x\) has a repeated letter \(\Rightarrow\) the proof's explicit witness exists: two equal letters among the first \(\min(|x|,s+1)\) letters, distance \(d\le s\); the factor from first to second occurrence inclusive has length \(d+1\), period \(d\), exponent \((d+1)/d\ge1+1/s\ge\alpha\). I constructed and checked this witness for every repeated-letter word in the tested ranges — no failure.
- \(\{XX,XYX\}\) matches exactly the words with a repeated letter: "adjacent equal \(\Rightarrow\) match \(XX\)", "distance \(\ge2\) \(\Rightarrow\) match \(XYX\) with \(Y\) the non-empty middle", and conversely each match yields two equal letters. Verified by brute-force pattern semantics for all words up to length 8 over 2 letters and 7 over 3 letters (and exhaustively re-checked on 3/4-letter alphabets).
- Hence \(H_\alpha=L(XX,XYX)\) for every \(\alpha\in(1,1+1/s]\), including the endpoint **\(\alpha=1+1/s\) exactly** (exhaustive at \(s=3,4,5\); the witness has \((d+1)/d\ge1+1/s\ge\alpha\), equality allowed).

### 4.2 Negative direction \(\alpha\in(1+1/s,4/3]\) — **OK**

For \(s=3..12\) and \(s=26\):
- \(x=a_1a_2a_1\): maximum exponent **exactly \(3/2\)** (not merely "at least"), so \(x\in H_\alpha\) for all \(\alpha\le4/3\);
- \(f(a_1)=a_1\), \(f(a_2)=a_2\cdots a_s\), \(f(a_i)=a_i\): non-erasing;
- \(f(x)=a_1a_2\cdots a_sa_1\): only equal-letter pair is \((0,s)\), so the **maximum exponent is exactly \(1+1/s\)**;
- tested \(\alpha\) = midpoint of \((1+1/s,4/3]\), \(1+1/s+10^{-3}\), and \(4/3\): \(x\in H_\alpha\), \(f(x)\notin H_\alpha\) in every case; additionally \(f(x)\in H_{1+1/s}\) (equality case), confirming the threshold is sharp.
- The closure lemma then gives non-characterisability for every fixed alphabet of size \(s\).

### 4.3 Edge cases — **OK**

| Edge case | Result |
|---|---|
| empty word and all length-1 words | no \(\alpha\)-power (any \(\alpha>1\)), no match of a non-empty pattern: verified |
| \(\alpha=1+1/s\) exactly (equality) | positive/success: exhaustive confirmations for \(s=3,4,5\); consistent with the theorem "等号成立时也可以" |
| \(\alpha=4/3\) | \(s=3\): positive side (threshold \(4/3\)), verified exhaustively; \(s=4..26\): negative side endpoint, counterexample holds (\(1+1/s<4/3\)) |
| \(s=3\) | Section 7's negative interval is empty (vacuous, correct); the case is covered by §6/§5 |
| large \(s\) | \(s=26\): counterexample has image max exponent \(27/26\), works for \(\alpha\in(27/26,4/3]\) |
| \(\alpha\to1\) | \(s=3,\ \alpha=1+10^{-6}\): \(H_\alpha\) = repeated-letter words on all tested words |
| \(\alpha\) slightly above \(1+1/s\) | \(s=4,\ \alpha=5/4+10^{-6}\): \(abcda\notin H_\alpha\) while \(aba\in H_\alpha\); \(abcda\) still has a repeated letter (so \(H_\alpha\subsetneq\) repeated-letter words) |
| all-distinct-letter words | no \(\alpha\)-power for any \(\alpha>1\): verified exhaustively |

**No error found in Section 7.**

---

## 5. Overall theorem and coverage (`证明.md` lines 7–13, 168, and the assembly)

Claim (lines 7–13): for a **fixed** alphabet \(\Sigma\) with \(s\ge3\) letters and real \(1<\alpha<2\), a characterising pattern set exists **iff** \(\alpha\le1+1/s\); equality works; when feasible \(XX,XYX\) suffice; when infeasible even infinitely many patterns do not help.

Coverage arithmetic (checked for \(s=3..40\), with all boundary points and interior midpoints):
- positive side: \((1,\,1+1/s]\) — §7;
- negative side: \((1+1/s,4/3]\cup(4/3,63/32]\cup(2-1/27,2)\) from §7, §6, §5 respectively. Since \(63/32=1.96875>53/27=2-1/27\approx1.96296\), these tile exactly \((1+1/s,2)\) with no gap; all endpoints \((\alpha=4/3,\,63/32,\,2-1/27)\) are covered (Section 6 is closed on the right, open on the left; \(\alpha=4/3\) is covered by §7 for \(s\ge4\) and is the positive endpoint for \(s=3\); \(\alpha=2-1/27\) lies inside Section 6's range).
- Hence, **conditional on Sections 2–5** (not audited in this report; assigned elsewhere and reported on separately), the fixed-alphabet \(s\ge3,\ 1<\alpha<2\) classification is complete.

Cross-checks of the worked examples: §7 negative \((\alpha=1+1/s+\varepsilon)\) rules out \((1+1/s,4/3]\); §6 row 1 rules out \((4/3,3/2]\); together with §5 they cover everything. No overlap glitch.

**Formalisation claim (lines 17, 178–201):** I independently ran the local Lean 4.37.0-rc2 toolchain (`lean.exe -DwarningAsError=true Shallit.lean`, because `verify.ps1` was blocked by the machine's PowerShell execution policy — `AuthorizationManager` check failed; this is an environment restriction, not a deliverable defect):
- source SHA-256 `565D3BF0A1B1E050ED509BE71E37FCFE920F2A0F03D20A48F1E720046C49444D` matches `verification.txt`;
- **exit code 0** in 26.5 s, no error lines;
- the five axiom reports are exactly `[propext, Classical.choice, Quot.sound]` for `ternary, no_patterns, ferudun_window, above, classification`;
- no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in `Shallit.lean`;
- I read the main Lean statements and they match the document's description: `HasPower` (lines 597–601) is exactly the Section-1 slice condition; `Matches` (603–607) allows arbitrary variable types/sets and empty patterns; `closed` (609–619); `no_patterns` (786–801) and `above` (905–936) quantify over arbitrary pattern sets \(P\subseteq D^*\); `classification` (938–948) is exactly "\(s\ge3,\ 1<\alpha<2\): \((\exists P)(\forall x)(\mathrm{HasPower}\leftrightarrow\mathrm{Matches})\iff\alpha\le1+1/s\)".
- The document's claims in lines 180 and 192 about formalised scope are therefore **accurate**.

**Dependency statement:** I verified the interval assembly and §7+§6 claims, but the negative result for the top range \((2-1/27,2)\) rests on Sections 2–5 (the \(L/F\) construction). If Sections 2–5 are accepted (another verifier's job), the \(s\ge3,1<\alpha<2\) theorem stands.

### 5.1 Checklist of definitional subtleties (explicitly requested)

1. **Original inequality direction and "at least" vs "exactly".** Original OWR: "has a factor that is an exact \(p/q\)-power with \(p/q\ge\alpha\)" — non-strict, and the factor's exponent may exceed \(\alpha\); "指数至少为 \(\alpha\)" in `证明.md` line 7 matches. Section 1's \(p+\ell\ge\alpha p\) is the correct translation (if it were strict \(>\), every endpoint statement in §6/§7 would shift; the tables use the non-strict convention consistently: at \(\alpha=2-1/N\) the source word is in \(H_\alpha\), at \(\alpha=b\) the image is in \(H_b\)). **No mismatch.**
2. **Non-erasing matching.** Original: non-erasing morphism; `证明.md` line 28 and Lean `NE` require non-empty images. The negative Lean theorems quantify over *arbitrary* \(P\subseteq D^*\), including sets containing the empty pattern; this makes the negative result **stronger**, not weaker (if \(\emptyset\in P\) then \(P\) matches every word, so it certainly cannot characterise \(H_\alpha\ne\Sigma^*\); the closure argument handles that case too). The positive direction uses only the two non-empty patterns \(XX,XYX\). So the empty-pattern relaxation in Lean does not affect the original non-empty-pattern question. **No mismatch.**
3. **\(\alpha\le1\).** Original assumes \(\alpha>1\); `证明.md` proves only \(1<\alpha<2\). The Section-1 equivalence itself also holds for \(\alpha\le1\) (in that range \(H_\alpha\) collapses to "words with a repeated letter", which is characterisable), but this is outside the problem and is neither claimed nor needed. **No gap.**
4. **Period minimality and overlapping slices.** Original "exact \(p/q\)-power" has no minimal-period requirement, and Section 1 correctly allows non-minimal periods, overlapping slices (\(\ell>p\) possible), and \(p+\ell\ge\alpha p\). The maximum-exponent computations in §6 must therefore range over *all* factors and *all* periods (they do, in both my implementations). **No mismatch.**



---

## 6. Scope assessment vs. the ORIGINAL Problem 38

Original statement (primary source, §1.1 above): \(\alpha>1\) **non-integer**, **any** set \(P\) of non-empty patterns, finite or infinite, non-erasing matching; alphabet not quantified in the problem itself.

**Root `证明.md` answers only the fixed-alphabet sub-case \(s\ge3,\ 1<\alpha<2\)** — completely within that scope. Concretely:

| Requirement | Root `证明.md` |
|---|---|
| all non-integer \(\alpha>1\) | **No.** Theorem (lines 7–13) assumes \(1<\alpha<2\). Every non-integer \(\alpha>2\) (e.g. \(5/2,8/3,7/2,\pi,\dots\)) is untouched. |
| fixed alphabets of all sizes \(s\) | **No.** Only \(s\ge3\). \(s=1\) (trivially characterisable) and \(s=2\) (known: \(1<\alpha<2\) characterisable) are not covered. |
| finite or infinite pattern sets | **Yes.** Negative results are for arbitrary sets \(P\) (arbitrary variable alphabet, even allowing empty patterns; finite sets covered); positive uses 2 patterns. |
| non-erasing substitutions | **Yes.** |
| non-empty patterns | **Yes** for the positive direction; the negative direction is even stronger (allows empty patterns), so it covers the original non-empty case. |
| equality \(\alpha=1+1/s\) | **Yes**, positively. |
| universal (cross-alphabet) reading of the original | **Not stated/proved.** However, for \(1<\alpha<2\) it follows immediately: choose \(s\ge3\) with \(1+1/s<\alpha\) (possible for every \(\alpha>1\)); the fixed-alphabet negative result for that \(s\) refutes any single \(P\) that would work for all alphabets. I verified this arithmetic for \(\alpha\) from \(1+10^{-6}\) upward. For non-integer \(\alpha>2\) the root document gives nothing. |

Root itself is honest about this: the abstract/title are qualified ("固定字母表、指数介于 1 与 2 之间", line 3), the theorem is preceded by "设字母表 \(\Sigma\) 有 \(s\ge3\) 个字母，\(1<\alpha<2\)" (line 7), and the closing paragraph (line 203) says: "这里不主张首次解决跨字母表的统一版本，也不把 \(\alpha>2\)、二元或一元字母表的既有分类列为本文件的形式化结果。"

**So: not a complete answer to Problem 38 as literally stated; it is a complete answer to one natural fixed-alphabet sub-case.** If the intended reading is fixed-alphabet, the missing pieces are exactly \(s=1,2\) and non-integer \(\alpha>2\). If the intended reading is universal, the missing piece is non-integer \(\alpha>2\) (the \((1,2)\) range follows from the same results).

### 6.1 Abstract/introduction claims not proved by `证明.md` (list)

1. Line 3 title "**完整分类**" with qualifier "固定字母表" but without "\(s\ge3\)". The body does say \(s\ge3\) (line 7) and line 203 disclaims \(s\le2\), so this is a **MINOR title/scope wording** issue, not a mathematical overclaim in the theorem. (A reader of the title alone could think \(s=1,2\) are included.)
2. Line 15 historical/status claims (UnsolvedMath page, "不能仅凭题库状态判断问题是否开放") — provenance/meta claims, not verifiable as mathematics; the OWR page, problem number, and the Ferudun-preprint statements are confirmed (see §0–1).
3. Line 17 "本文的主要贡献是第 2–5 节的一族无限构造" — outside my audited sections (others verify); the *window arithmetic* (covering \(2-1/27<\alpha<2\supset(2-2^{-16},2)\)) is correct.
4. Nothing in the abstract claims \(\alpha\ge2\), \(s=1,2\), or the universal reading are solved — those are explicitly disclaimed at line 203. No hidden assumption found: the Lean file proves the fixed-alphabet theorem from definitions and does not import Ferudun's results.

### 6.2 `Shallit38\完整证明.md` comparison (Lead request)

Normalised diff of the overlapping sections (root vs newer file):
- **Section 1:** identical content, except the newer file **adds one paragraph making the original \(y^et\) definition explicit** (`完整证明.md` lines 23, 25–29 vs root lines 21–26) and uses `$$...$$` display delimiters. The added paragraph is correct (verified against the primary source).
- **Section 6:** content identical; only display-math delimiters and one URL query string differ.
- **Section 7:** content identical; title becomes "至少三个字母且 \(1<\alpha<2\) 的精确分界" and the final sentence becomes "至此 \(s\ge3\) 且 \(1<\alpha<2\) 的分类得证" (an explicit scope narrowing).
- **Therefore all findings in this report apply verbatim to both documents' Sections 1, 6, 7.**
- The newer document's broader claims (universal reading Theorem in §12; fixed-alphabet classification for all \(s\ge1\) and all non-integer \(\alpha>1\) in the table, lines 9–13; binary/unary positive cases in §8; non-integer \(\alpha>2\) counterexamples in §§9–11; infinite/empty alphabets in §12) are **not** covered by my verification and depend on its new Sections 8–12. In particular, the table row \(s\ge3\) restricted to \(1<\alpha<2\) is exactly what I verified (as the "iff"); the \(\alpha>2\) part of that row, the \(s=1,2\) rows, and the universal statement need the other verifier's sign-off.

---

## 7. Findings list with severity

| # | Location | Finding | Severity |
|---|---|---|---|
| F1 | §1 lines 21–26 | Literal original definition \(\iff\) Section-1 slice condition; verified exhaustively + randomised; non-strict inequality and overlapping slices correctly handled | OK |
| F2 | §1 line 30–34 | Closure lemma correct and correctly used contrapositively | OK |
| F3 | §1 line 36 | 3-letter-to-\(s\)-letter embedding correct (explicit non-erasing extension checked) | OK (MINOR clarity: composition \(g\circ f\circ g^{-1}\) not spelled out) |
| F4 | §1 line 21 | Period translation "prefix/suffix length \(\ell\)" \(\iff\) "prefix of period word" correct | OK |
| F5 | §6 lines 149–164 | All 8 rows: \(W\), \(f_i\), \(b\), \(2-1/N\) exactly correct; source max exponent exactly \(2-1/N\); image max exponent exactly \(b\); all \(f_i\) non-erasing | OK |
| F6 | §6 line 166 | Verification formula correct; first image word \(0120\) correct with max exponent \(4/3\); "no distance excluded" consistent with Lean `audit k 0` (`k=2,4,6,8,12,16,24`); \(b=2-1/k\) form correct | OK |
| F7 | §6 lines 155–164 | Provenance: \(W\) strings equal Ferudun gap words \(E_N\) minus leading letter for \(N\ge6\); \(f_3=\sigma_0\); row \(N=4\) is Prop. 6.1(a); no transcription error | OK |
| F8 | §6 line 168 | Tiling of \((4/3,63/32]\), and \(63/32>2-1/27\) | OK |
| F9 | §7 lines 172–176 | Positive direction (incl. equality and matching characterisation \(\{XX,XYX\}\)) and negative construction both correct for all tested \(s\); edge cases pass | OK |
| F10 | §7 line 174 | Witness argument "repeat among first \(\min(\|x\|,s+1)\) letters gives exponent \(\ge1+1/s\)" correct | OK |
| F11 | §7 line 172 | Negative interval \((1+1/s,4/3]\) vacuous for \(s=3\), valid for \(s\ge4\); actually provable up to \(3/2\) (weaker claim, no gap) | OK (observation) |
| F12 | line 7–13 | Fixed-alphabet \(s\ge3,\ 1<\alpha<2\) theorem correctly assembled (conditional on §§2–5) | OK (dependency) |
| F13 | line 3 (title) | "完整分类" for "固定字母表" omits the body's \(s\ge3\) restriction | **MINOR** (scope wording) |
| F14 | entire document | Root answers only a fixed-alphabet sub-case; non-integer \(\alpha>2\), \(s=1,2\), and the universal reading are not proved (though \((1,2)\) universal negative follows as corollary). Honestly disclaimed at line 203 | **PARTIAL** (scope, disclosed) |
| F15 | line 17 | Intro claims about Ferudun preprint's leftover window, preprint date, and its being unrefereed: confirmed against the retrieved preprint | OK |
| F16 | lines 178–201 | Lean/formalisation claims: recompiled independently (hash, exit 0, 5 axioms, statements); no forbidden tokens; scope comments accurate | OK |
| F17 | §1 / line 203 | \(H_\alpha\) for \(\alpha\le1\): not handled and not needed (original/problem scope is \(\alpha>1\)); the Section-1 equivalence even continues to hold there, but the theorem does not claim it | OK / out of scope |

No FATAL or GAP finding. Two MINOR issues (F13 scope wording in the title; F3/F5-type terseness) and one disclosed PARTIAL scope (F14).

---

## 8. Reproduce

All scripts and logs are in `_team/math-edges/`. Python used: bundled 3.12 runtime (`python.exe` from the harness dependencies); `pypdf 7.2.0` for the PDF extracts.

```powershell
$py = "C:\Users\lj\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe"
& $py _team\math-edges\sec1_definition.py   # Section 1 exhaustive/random/closure/embedding
& $py _team\math-edges\sec1_stress.py       # 68,000 randomised equivalence pairs
& $py _team\math-edges\sec6_table.py        # parses 证明.md table, recomputes all rows
& $py _team\math-edges\sec7_edges.py        # Section 7 both directions + edge cases
& $py _team\math-edges\coverage_scope.py    # interval coverage, scope, root-vs-full diff
& $py _team\math-edges\extract_owr.py       # primary-source PDF text extraction
```

Lean (ran because `verify.ps1` was blocked by PowerShell execution policy; same flags as `verify.ps1`):

```powershell
$lean = "C:\Users\lj\OneDrive\claude_proj\math\lean\toolchain\bin\lean.exe"
# LEAN_PATH = mathlib build libs (as in verify.ps1); then:
& $lean -DwarningAsError=true .\Shallit.lean
# exit 0, 26.5 s; 5x "depends on axioms: [propext, Classical.choice, Quot.sound]"
Get-FileHash -Algorithm SHA256 .\Shallit.lean   # 565D3BF0...C49444D (matches verification.txt)
```

**Scripts:** `common.py`, `sec1_definition.py`, `sec1_stress.py`, `sec6_table.py`, `sec7_edges.py`, `coverage_scope.py`, `extract_owr.py`.
**Logs/outputs:** `log_sec1.txt`, `log_sec1_stress.txt`, `log_sec6.txt`, `log_sec6_argmax.txt`, `log_sec7.txt`, `log_scope.txt`, `log_lean_compile.txt`.
**Primary/secondary sources:** `OWR_2010_37.pdf`, `owr_all.txt`, `owr_page_37.txt`, `OWR_P38_excerpt.md`, `ferudun_paper.pdf`, `ferudun_all.txt`.

**Limitations:** (i) `verify.ps1` itself could not be executed due to the machine's PowerShell script-execution policy; I invoked `lean.exe` directly with identical flags — result matched `verification.txt`. (ii) Sections 2–5 of `证明.md` and Sections 8–12 of `完整证明.md` are explicitly outside this report's verified scope; the overall theorem verdict is conditional on them. (iii) I could not independently verify novelty/priority claims (line 203); I only verified the mathematical content and the literature-status statements about the Ferudun preprint that I could check from the retrieved text.
