# From repeated letters to Shallit's Problem 38: a guide for everyone

> **No mathematics background needed.** All you need is the idea of a string of symbols and of a
> repetition. By the end you will know what this problem is really asking, what the answer is, why
> the answer is what it is, what the key idea of the proof is, and what this work adds.
> The guide is progressive: stop wherever it stops being fun.

**Contents**

- [0. The 60-second version](#0-the-60-second-version)
- [1. A small game](#1-a-small-game)
- [2. The strength of a repetition: the exponent](#2-the-strength-of-a-repetition-the-exponent)
- [3. Templates: sentences with blanks](#3-templates-sentences-with-blanks)
- [4. The question: can templates capture "strong enough" repetition?](#4-the-question-can-templates-capture-strong-enough-repetition)
- [5. The answer](#5-the-answer)
- [6. Why strong repetition cannot be captured: a four-character magic trick](#6-why-strong-repetition-cannot-be-captured-a-four-character-magic-trick)
- [7. Deep water: why exponents close to 2 are hard](#7-deep-water-why-exponents-close-to-2-are-hard)
- [8. What is actually new here](#8-what-is-actually-new-here)
- [9. Machine verification: mathematics that is "compiled"](#9-machine-verification-mathematics-that-is-compiled)
- [10. Frequently asked questions](#10-frequently-asked-questions)
- [11. Mini-glossary](#11-mini-glossary)
- [12. Going deeper](#12-going-deeper)

---

## 0. The 60-second version

**The question.** Fix a threshold α (say 2.5). Is there a fixed set of *templates* — sentences with
blanks such as `XX` or `XYX` — such that

> a string contains a repetition of strength at least α  ⟺  some factor of the string matches one
> of the templates

— for **every** string? In words: **can the property "it repeats strongly" be described exactly by
template matching?**

**The answer.** Let the alphabet have s letters.

| Situation | Possible? |
|---|---|
| s = 1 | **Yes**, for every non-integer α |
| s = 2 | **Yes iff** 1 < α < 2 |
| s ≥ 3 | **Yes iff** α ≤ 1 + 1/s |
| one template set that works for every alphabet | **Never** (for every non-integer α) |
| α > 2 (non-integer) | **Never** (for alphabets with ≥ 2 letters) |

When the answer is yes, **two templates** `XX` and `XYX` suffice. When the answer is no, no set of
templates helps — not even an infinite one.

**Why the threshold is 1 + 1/s.** Among s+1 letters two must coincide; the closest pair of equal
letters is at distance at most s, and the piece they delimit has exponent at least 1 + 1/s. Hence
below that threshold, "contains an α-power" is the same as "contains two equal letters" — and that
is exactly what `XX` or `XYX` matches. Above it, repetitions become rare and long, and template
language fails.

**This work.** A 2026 unrefereed preprint settled every case except a tiny window
`2 − 2⁻¹⁶ < α < 2` (roughly 1.9999847 to 2), which it explicitly left open. This work closes the
whole interval `2 − 1/27 < α < 2` (roughly 1.96296 to 2) with a new infinite construction, thereby
completing the classification, and formalises everything in **Lean 4** for machine checking, with
five independent verification reports.

![Threshold picture](images/thresholds.png)

*Figure 1: alphabet size s versus threshold α (non-integer only). Green = a template set exists;
red = none exists. The curve is α = 1 + 1/s.*

---

## 1. A small game

Which of these strings "repeats the most"?

```
abab
ababa
abcabcabc
```

Most people say `abcabcabc`, because it repeats three times neatly; then `ababa`; then `abab`.
The mathematical measure is slightly different: **strength = length ÷ period** (the length of the
shortest repeating block).

| String | Repeated block | How many times | Strength (exponent) |
|---|---|---|---|
| `abab` | `ab` | 2 | 2 |
| `ababa` | `ab` | 2.5 (the last copy is cut short) | 5/2 = 2.5 |
| `abcabcabc` | `abc` | 3 | 3 |

Note `ababa`: a repetition that is cut in the middle. Mathematicians call such a thing a
**fractional power** — and this is precisely why α does not have to be an integer in our problem.

> **Everyday examples.** A melody that goes "do-re-mi, do-re-mi, do…"; "hahahahaha"; a paragraph of
> text copied twice in an essay; `CAGCAGCAG…` in DNA. Mathematicians study the bare skeleton of
> these phenomena: repetition structure in strings of symbols.

## 2. The strength of a repetition: the exponent

A precise version of the measure: a factor of a word is a **p/q-power** if it consists of a block
repeated and then a prefix of the block. Its **exponent** is

$$\text{exponent} = \frac{\text{length of the factor}}{\text{length of the block}} = \frac{p+\ell}{p},$$

i.e. "how many times it repeats". For example, `abab` has exponent 2, `ababa` has 2.5, `aaaa` has 4.
Common names: exponent 2 = **square** (`ww`), exponent 3 = **cube** (`www`), non-integer exponent =
**fractional power**. The threshold α is how strong a repetition you demand.

> Quick exercise: the exponent of `abcabcab`? → least period 3, length 8, so 8/3 ≈ 2.67.

## 3. Templates: sentences with blanks

A **template** (or **pattern**) is a sentence with placeholders. The two most useful ones:

- `XX`: *the same non-empty block, twice* — it describes all squares: `abab`, `aaaa`, `0101`, …
- `XYX`: *a block, then anything non-empty, then the same block* — `aba`, `abacaba`, `0 12 0`, …

![How templates match](images/patterns.png)

*Figure 2: the templates `XX` and `XYX`. Placeholders must be filled with **non-empty** words
("non-erasing").*

A classical example: an **overlap** (shape `a x a x a`) is captured not by one template but by two,
`XXX` or `XYXYX`. This is Shallit's own illustration of "a set of templates captures a repetition
property", and it is the model for our question.

## 4. The question: can templates capture "strong enough" repetition?

Fix a threshold α. Ask:

> Is there a set of templates (finite or infinite) such that for **every** string x:
> **x contains a repetition of exponent at least α** ⟺ **some factor of x matches a template in the set**?

This is **Problem 38** from Shallit's 2010 Oberwolfach report (the verbatim excerpt is in
[`../paper/OWR-problem-38-excerpt.md`](../paper/OWR-problem-38-excerpt.md)). A few details matter:

- α must be **non-integer**. The integer case is trivial: if α = k, the single template `X^k`
  works, because any repetition of exponent at least k contains, at its start, a perfect k-th power.
- The template set may be **infinite** — so a negative answer must defeat every set.
- Placeholders must be filled with **non-empty** words ("non-erasing").
- The problem **does not say whether the alphabet is fixed or the same template set must work for
  all alphabets**. Both readings are answered by this work; the universal reading is more
  pessimistic.

## 5. The answer

For a fixed alphabet of s letters (e.g. s = 3 means symbols 0, 1, 2):

| Alphabet size | A template set exists exactly when | Explicit set in the positive case |
|---|---|---|
| s = 1 | **every** non-integer α | `X^⌈α⌉` |
| s = 2 | **iff** 1 < α < 2 | `{XX, XYX}` for α ≤ 3/2; `XX` for 3/2 < α < 2 |
| s ≥ 3 | **iff** α ≤ 1 + 1/s (endpoint included) | `{XX, XYX}` |

Additionally: one template set for **all** finite alphabets — impossible for every non-integer α;
α > 2 non-integer — impossible for alphabets with at least two letters; infinite alphabet —
impossible; empty alphabet — trivially yes (the empty set).

**Why 1 + 1/s?** Among s+1 letters two coincide (pigeonhole). The closest pair of equal letters is
at distance d ≤ s; the factor from the first to the second occurrence has length d+1 and period d,
so exponent (d+1)/d = 1 + 1/d ≥ 1 + 1/s. Conversely, any exponent > 1 repetition contains two equal
letters. Hence for α ≤ 1 + 1/s:

> "contains an α-power" ⟺ "contains two equal letters" ⟺ "matches `XX` or `XYX`".

That is the positive half, with the two simplest templates. For s = 3 the threshold is
1 + 1/3 = 4/3: α = 1.2 is fine, while α = 1.5 is already impossible — a surprisingly sharp change.

> **Why is s = 2 special?** Every binary word of length at least 4 contains a square (`ww`).
> So on two letters the single template `XX` works all the way up to α = 2, beyond the 1+1/s = 3/2
> threshold.

## 6. Why strong repetition cannot be captured: a four-character magic trick

How do you prove that *no* template set works for α > 1 + 1/s? With a beautiful idea:

> **Template matching is preserved by replacing each letter with a non-empty block.**
> If a word x matches a template, then the word obtained by substituting blocks for letters still
> matches the **same** template.

Why? A match is just "fill the placeholders with words"; composing the two substitutions is again a
legal filling.

Therefore, to defeat a template set it is enough to produce a pair of words:

1. the original word x **has** a strong repetition (exponent ≥ α);
2. a letter-to-block substitution turns x into a word y;
3. y **does not** have such a repetition.

Then, if a characterising template set existed, x would match some template, hence (substitution
preserves matching) y would match the same template, hence y would also contain an α-power — a
contradiction. **The argument does not care how large the template set is, so infinitely many
templates do not help either.**

The smallest example uses three symbols and four characters:

![The magic substitution 020 → 0120](images/the-trick.png)

*Figure 3: `020` has exponent 3/2. Replacing `2` by `12` gives `0120`, whose best exponent drops to
4/3. Hence for every 4/3 < α ≤ 3/2, the left word has an α-power and the right one does not.*

This one example rules out all template sets for α ∈ (4/3, 3/2]. Larger α require cleverer and
longer "magic substitutions" — and that is exactly where the difficulty of the problem lies.

## 7. Deep water: why exponents close to 2 are hard

When α is close to 2, the repetition you are looking for is almost an exact copy of a whole
segment (exponent 2 means a perfect copy). Such repetitions:
- barely exist in short words;
- require longer and longer words;
- cannot be covered by finitely many examples — one needs an **infinite scheme** producing a
  counterexample for every α.

The history is roughly this:

1. **2010** — Shallit poses Problem 38 in the Oberwolfach report; the report records that Currie
   and Cassaigne suggested ways to prove impossibility "for some restricted ranges of α", adding
   that "some further work is still needed to cover all α > 1".
2. **October 2026** — an unrefereed preprint (Ferudun) makes major progress: it answers the
   universal reading and settles the fixed-alphabet case **except the window**
   `2 − 2⁻¹⁶ < α < 2`. It explicitly states that this window remains open and outlines a possible
   route (without proving it).
3. **December 2026 (this repository)** — a **new construction** covers the whole interval
   `2 − 1/27 < α < 2` (which contains the window), completing the classification, and everything
   is formalised and machine-checked.

![The last window](images/coverage.png)

*Figure 4: distance δ = 2 − α to the exponent 2, on a logarithmic scale (left = closer to 2).
Orange: the previously open window, now closed. Green: overlap of the two proofs. Blue: closed by
earlier work. This work covers every δ < 1/27, i.e. the whole interval (2 − 1/27, 2).*

**The new construction, in plain words** (details in [Section 3 of the paper](../paper/shallit-38.md)):

1. Build a word U such that inside U² — "U squared" — **only the full copy of U onto itself** is a
   very strong repetition, while all other repetitions are short (this is the "gap condition" G_K).
2. Use two substitutions: L stretches every letter into a 13-letter block; F stretches one special
   letter into a 31-letter block.
3. Delete one special letter from the end of the second copy of U — this **shortens the strongest
   repetition by 31 letters**, while the other, short repetitions are barely affected.
4. A length induction shows that, for every α however close to 2, one can build a long enough U so
   that after the deletion the maximum exponent is **strictly below α**, while the original word's
   exponent is **above α**.

Analogy: **copy a recording exactly, then secretly cut the last 31 seconds off the second copy —
the overall similarity drops just below the threshold, while the other passages are unaffected.**
That is the technical heart of this work.

## 8. What is actually new here

To be honest (the paper says the same):

- **Not new:** the negative answer for the universal reading, the fixed-alphabet classification
  outside the window, some finite counterexamples, and the ideas behind the binary construction —
  these come mostly from the unrefereed 2026 preprint (some of them elementary or possibly
  folklore).
- **New:** the infinite construction that closes the last window (covering 2 − 1/27 to 2), the
  complete self-contained proof of all cases, and the **Lean 4 formalisation** of the whole
  classification.
- **Not claimed:** "first solution of the whole problem". The honest description is:
  **"a complete, machine-verified proof of the last open window, plus a complete exposition and
  formalisation of the resulting classification."**

## 9. Machine verification: mathematics that is "compiled"

Everything is written in **Lean 4**, a proof assistant: a programming language whose programs are
mathematical proofs. Its **kernel** checks every inference step; if the kernel accepts, the theorem
is proved from the given definitions.

- The development is also checked by a **second, independent kernel** (Nanoda), like compiling
  with two different compilers.
- Five independent verifiers (human-directed AI reviewers and independent programs) re-derived the
  mathematics and the finite data from scratch — about one million exact arithmetic checks, no
  failures found.
- This is not "peer review", but it is much stronger than "we ran the program and nothing crashed":
  **the proof itself was checked line by line by the machine.**

See [`../formalization/`](../formalization/) for the source and one-command checking scripts, and
[`../verification/`](../verification/) for the full reports.

## 10. Frequently asked questions

**Q: Even infinitely many templates fail? Why?**
A: Because the negative proof uses a structural trap (the substitution trick of Section 6), not
counting templates. Once you have one pair "word with a repetition → image without one", every set
of templates fails.

**Q: Why is the integer α case excluded?**
A: For integer α = k the single template `X^k` works, so the answer is trivially yes. Only the
non-integer case is interesting.

**Q: Why does the alphabet size s matter so much?**
A: It sets the "cheapest available strong repetition": in s letters the closest two equal letters
are at most s apart, giving exponent at least 1 + 1/s.

**Q: What does "non-erasing" mean?**
A: Placeholders must be filled with non-empty words; otherwise templates could vanish into nothing,
which would change what they can express.

**Q: What about α = 2?**
A: 2 is an integer, excluded by the problem. The single template `XX` settles it.

**Q: Is this just a reformatting of someone else's result?**
A: No. The earlier (unrefereed) preprint explicitly left an open window; this work supplies a new
construction that closes it, and machine-verifies the whole classification. But a large part of
the content is a re-proof of prior results, and the paper says so.

**Q: Does this have applications?**
A: Currently the value is **theoretical**: it draws the exact boundary of what pattern language can
express about repetition. It relates to the classical theory of avoidable repetitions, to string
structure, and to formal verification methods. Do not oversell it as an immediate practical tool.

## 11. Mini-glossary

| Term | Plain meaning |
|---|---|
| alphabet | the set of allowed symbols; its size is s |
| word | a finite string of symbols |
| factor | a contiguous substring |
| period | if symbols p positions apart agree, p is a period |
| exponent | length ÷ least period = "how many times it repeats" |
| square / cube | exponent 2 / exponent 3 |
| fractional power | a repetition with non-integer exponent, e.g. 2.5 |
| template / pattern | a sentence with placeholders, e.g. `XX`, `XYX` |
| match | after filling placeholders with non-empty words, it equals a factor |
| non-erasing | placeholders must receive non-empty words |
| characterise | "contains the repetition" ⟺ "matches a template from the set" |
| threshold | here, the critical value 1 + 1/s |
| formal verification | a proof written so that a computer kernel can check it line by line |

## 12. Going deeper

- **The human-readable paper (English)**:
  [paper/shallit-38.md](../paper/shallit-38.md) — the next step: full proofs, verification
  chapter, discussion;
- **Chinese technical version**: [paper/shallit-38-zh.md](../paper/shallit-38-zh.md);
- **The original problem** (excerpt from the Oberwolfach report):
  [paper/OWR-problem-38-excerpt.md](../paper/OWR-problem-38-excerpt.md);
- **Lean source and how to check it**: [formalization/README.md](../formalization/README.md);
- **Independent verification reports**: [verification/VERIFICATION.md](../verification/VERIFICATION.md);
- **The repository**: [shallit38-fractional-powers](https://github.com/LiuJin3042/shallit38-fractional-powers).

---

*The figures are generated by [`images/make_figures.py`](images/make_figures.py) (matplotlib only,
fully reproducible). If anything in this guide is unclear, please open an issue.*
