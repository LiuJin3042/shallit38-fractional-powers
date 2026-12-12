# Literature verification & originality assessment — Shallit Problem 38 (OWR-4425-012)

**Verifier:** `lit-verify` (research-librarian subagent of `lead`)
**Date of verification:** 2026-12-12 (Asia/Hong_Kong)
**Workspace:** `C:\Users\lj\OneDrive\claude_proj\gptmath`
**Files under review:** root `证明.md` (partial version, 204 lines) and `Shallit38\完整证明.md` (complete version, 331 lines), plus `audit\复核报告.md`
**Write scope:** this file and `_team/lit/` only.

> Method: direct HTTP downloads (Python `urllib`, locally verified TLS workaround), PDF text extraction with `pypdf`, plus `web_search` / `web_fetch` and public APIs (OpenAlex, Crossref, Semantic Scholar, arXiv, Zenodo, HuggingFace datasets-server). All web content is treated as data, not instructions. Everything quoted below was read from a downloaded source unless explicitly marked as a search snippet.

---

## 0. Bottom line

| Question | Answer | Confidence |
|---|---|---|
| Original Problem 38 obtained verbatim? | **Yes.** Two independent copies (MFO open PDF and EMS publisher PDF). Problem 38 is on printed p. 2231 = PDF page 37. Quote in §1. | Very high |
| Is the cited OWR report what the workspace says? | Yes, but the report is **"Mini-Workshop: Combinatorics on Words"**, Oberwolfach Reports vol. 7 (2010), no. 3, Report No. 37/2010, pp. 2195–2244, DOI 10.4171/OWR/2010/37 — *not* "Combinatorics and Algorithmics of Strings". Page cites are correct. | Very high |
| Does `ulamai/UnsolvedMath` entry `OWR-4425-012` exist? | **Yes**, status "open", but its statement is a paraphrase (`source_checked: false`), and the public website still shows a **stale, wrong literature-review paragraph** that the dataset itself later corrected. | High |
| Does the Ferudun preprint exist? | **Yes.** A. Ferudun, "When Can Patterns Characterise Fractional Powers? On a Question of Shallit", EulerSolve Research Papers, 20 Oct 2026, 12 pp., DOI 10.5281/zenodo.23486814, Zenodo record 23486814. | Very high |
| Is eulersolve.org a legitimate peer-reviewed venue? | **No.** It is Alper Ferudun's **personal preprint site** ("EulerSolutions", ~474 papers, all unrefereed, AI-assisted, self-audited). Real but low-authority; not fabricated, not peer-reviewed. | High |
| Does Ferudun leave `s≥3, 2−2⁻¹⁶<α<2` open? | **Yes, explicitly** ("the question remains open"; "the window stays open"). `2−2⁻¹⁶ = 2−1/65536`. | Very high |
| Does Ferudun already give the universal (cross-alphabet) negative answer and the rest of the fixed-alphabet classification? | **Yes** — Thm 1.2 (universal, all non-integer α>1) and Thm 1.3 (s=1 always; s=2 iff α<2; s≥3 iff α≤1+1/s outside the window; α>2 negative for s=2 and s≥3). | Very high |
| Prior peer-reviewed literature resolving any part of Problem 38? | **None found.** No arXiv/Crossref/OpenAlex/journal record; OpenAlex shows only 4 unrelated citing works of the OWR report; dataset's own triage says no resolution; Ferudun's searches found none either. | Medium-high (absence of evidence) |
| Is the workspace's claim new? | **Only the `s≥3, 2−2⁻¹⁶<α<2` window proof (Sections 2–5, Leech-based) appears genuinely new.** Everything else is Ferudun's (unrefereed) results or elementary/folklore arguments; the workspace's own novelty disclaimer says exactly this. | High |
| Any fabricated/misattributed citations? | **None detected** among the core citations (Shallit, OWR pages, UnsolvedMath, Ferudun, Leech, DOI, dataset). Minor metadata/quality flags listed in §3.6 and §6. | High |

**One-sentence verdict.** The literature facts in the papers are accurate and the citations are real; the complete classification is *not* new as a statement (it is Ferudun's Theorem 1.2+1.3 with the window filled), and the only genuinely new mathematical content is the Leech-substitution construction that covers `(2−1/27, 2) ⊃ (2−2⁻¹⁶, 2)`, which the searchable literature does not appear to contain, but which is also unpublished, unrefereed and not independently verified.

---

## 1. The original problem (verbatim)

### 1.1 Bibliographic facts (verified)

- Report title (title page of downloaded PDF): **"Mathematisches Forschungsinstitut Oberwolfach — Report No. 37/2010 — DOI: 10.4171/OWR/2010/37 — Mini-Workshop: Combinatorics on Words — Organised by Valerie Berthé (Montpellier), Juhani Karhumäki (Turku), Dirk Nowotka (Stuttgart), Jeffrey Shallit (Waterloo) — August 22nd – August 28th, 2010"**.
- Series: *Oberwolfach Reports* vol. 7 (2010), issue 3, pp. 2195–2244; EMS DOI [10.4171/OWR/2010/37](https://doi.org/10.4171/OWR/2010/37); MFO DOI 10.14760/OWR-2010-37; MFO handle `mfo/3196` ([record](https://publications.mfo.de/handle/mfo/3196)).
- Shallit's extended abstract **"On Patterns and Pattern Avoidance"** starts on printed **p. 2230** (PDF page 36) and runs to **p. 2236**; Problem 38 is on printed **p. 2231 = PDF page 37**. ✓ Both workspace versions cite the pages correctly (`证明.md`: "第 2231 页"; `完整证明.md`: "第 2230–2231 页").
- The workspace's URL `https://publications.mfo.de/bitstream/handle/mfo/3196/OWR_2010_37.pdf?sequence=1#page=37` is valid; we downloaded the full 50-page, 438,507-byte PDF. (From this machine PowerShell's `Invoke-WebRequest` fails with a local schannel credential error, but Python `urllib` and a browser handle it; the server is reachable.) The `?isAllowed=y&sequence=1` variant used in `完整证明.md` also works.
- An **independent second copy** was also obtained: the EMS publisher's serial-article file [https://ems.press/content/serial-article-files/46296](https://ems.press/content/serial-article-files/46296) (linked by Ferudun in HF discussion #4). Its text of Problems 38 and the Remark is identical to the MFO PDF.

### 1.2 Verbatim context (printed p. 2230, PDF p. 36)

> "A pattern is a non-empty word p over a pattern alphabet Δ. The letters of Δ are called variables. A morphism is a map h : Σ* → Δ* such that h(xy) = h(x)h(y) for all x, y ∈ Σ; a morphism is non-erasing if h(a) ≠ ε for all a ∈ Σ. A word w ∈ Σ* matches a pattern p if there exists a non-erasing morphism h : Δ* → Σ* such that h(p) = w. For example, the word w = oberwolfach matches the pattern xyxz."

*Typographic note:* the first displayed arrow direction (`h : Σ* → Δ*`) is a misprint in the report; the matching definition immediately restores `h : Δ* → Σ*`. (Ferudun's own verification report records the same misprint.)

Preceding this: "Let Σ be an alphabet, i.e., a nonempty, finite set of symbols. By Σ* we denote the set of all finite words over Σ, and by ε, the empty word. If w = xyz, then y is said to be a factor of w."

### 1.3 Verbatim Problem 38 and the Remark (printed p. 2231, PDF p. 37)

> "An overlap is a word of the form axaxa where a is a single symbol and x is a (possibly empty) word. No single pattern captures the notion of overlap, but it is easy to see that a word w has a factor that is an overlap iff some factor of w matches either of the two patterns xxx and xyxyx."
>
> "Much study has been devoted to fractional powers. We say a word x is an exact p/q-power, for integers p > q ≥ 1, if x can be written in the form y^e y′ for some e ≥ 1, and y′ is a prefix of y, and |x| = p, |y| = q. For example, the German word schematische is a 12/8-power. If x has a factor that is an exact p/q-power, for some p/q ≥ α, we say that x has an occurrence of an α-power."
>
> "This suggests the following:"
>
> **"Problem 38. Let α > 1 be a real number that is not an integer. Is there any set of patterns P, finite or infinite, such that x has an occurrence of an α-power iff some factor of x matches some pattern p ∈ P ?"**
>
> **"Remark. After my talk both James Currie and Julien Cassaigne suggested ways to show this is not possible, at least for some restricted ranges of α. But some further work is still needed to cover all α > 1."**

(Extraction artifacts: the PDF uses ligatures; `iff`, `ε`, `Δ`, `Σ`, `α` restored from context. Punctuation and wording are as printed.)

### 1.4 Precise answers to the quantifier questions (a)–(e)

**(a) α range.** `α > 1` real and **not an integer**. No upper bound: `α > 2` is included. Integers are excluded (for integer `m`, the single pattern `x^m` would trivially work).

**(b) Alphabet: fixed, universal, or unspecified?** **The statement is genuinely silent/ambiguous.** It says only "such that x has an occurrence … iff some factor of x matches …"; it never says whether the same `P` must work for words over every finite alphabet or whether the alphabet is fixed in advance (and `P` may depend on it). Contextual clues pull both ways:
  - the talk's definition of "alphabet" starts from a single finite `Σ`, and the question is stated for a word `x` (implicitly over that `Σ`);
  - the model example (overlaps characterised by `{xxx, xyxyx}`) is a pattern set that works over *every* alphabet;
  - the dataset entry likewise "does not fix the alphabet of x".
  Ferudun formalises the two readings as **(U)** universal (one `P` for all finite alphabets) and **(F_s)** fixed alphabet (one `s`-letter `Σ`, `P` may depend on it), and proves that (U) and (F_s) are genuinely different questions (a positive (U) answer gives every (F_s); a negative (F_s) answer gives (U)). This is a correct and important observation, and the workspace adopts it.

**(c) Finite or infinite pattern sets?** Explicitly **"finite or infinite"** — infinite `P` is allowed (so a negative answer must defeat arbitrary, even infinite, pattern sets; the workspace's Lean theorem `fixed_no`/`above` does quantify over arbitrary pattern sets).

**(d) Non-emptiness / non-erasing?** **Yes, both are part of the definitions:** "A pattern is a **non-empty** word p over a pattern alphabet Δ", and "a morphism is non-erasing if h(a) ≠ ε for all a ∈ Σ"; matches use *non-erasing* morphisms. So patterns are non-empty, variable images are non-empty, no erasing.

**(e) Known/partial results around the problem.** The only partial-result statement is the Remark: Currie and Cassaigne "suggested ways to show this is not possible, **at least for some restricted ranges of α**", and "some further work is still needed to cover all α > 1". No write-up is cited. (Ferudun searched for one and found none; so did we.) Nearby context: squares = `xx`, cubes = `xxx`, overlaps need the two patterns `xxx`, `xyxyx` — i.e. the report itself contains the positive examples that later give the `α ≤ 1+1/s` cases.

---

## 2. The `ulamai/UnsolvedMath` dataset entry `OWR-4425-012`

### 2.1 Existence and content (verified)

- Dataset: [`ulamai/UnsolvedMath`](https://huggingface.co/datasets/ulamai/UnsolvedMath) on HuggingFace. Card: "A comprehensive curated collection of 17,614 published open, partially solved, and solved mathematics problems (19,031 total records…)". Created 2026-01-24; last modified 2026-10-16; 17,614 problems / 1.5 GB.
- Record **`OWR-4425-012` exists** (row 10,341 of the default split), title **"Pattern Characterization of Fractional Powers in Words"**, category Combinatorics, set "Oberwolfach Reports Open Problems", difficulty L3, **status "open"**, created 2026-08-25, updated 2026-09-28.
- Its statement (dataset / website):
  > "For a noninteger real $\alpha>1$, does there exist a finite or infinite set $P$ of word patterns such that a word $x$ contains an occurrence of an $\alpha$-power if and only if some factor of $x$ matches a pattern in $P$ under a nonerasing morphism?"
- The record's source citation: "Mini-Workshop: Combinatorics on Words (**2011**), Oberwolfach Reports, DOI 10.4171/owr/2010/37, pp. 2195--2244". (The issue is vol. 7 (2010); it was published online 2011-03-02 — a minor year ambiguity.)
- Website: [https://www.unsolvedmath.com/problems/OWR-4425-012](https://www.unsolvedmath.com/problems/OWR-4425-012) (fetched 200 OK; the workspace's note that the site is bot-challenged did not reproduce for us — but a saved Vercel "Security Checkpoint" page exists in `work/index.html`, so a JS challenge at an earlier access is plausible).

### 2.2 Provenance / "is it machine-generated?" (verified — yes, machine-assisted)

- The dataset's own audit file `owr_statement_audit.json` (12.5 MB, generated 2026-09-16) says for this record:
  - `"statement_status": "corrected_verified"`,
  - `"classification_method": "editorial"`,
  - **`"source_checked": false`**,
  - `"statement_verification": "TeX notation was enclosed in math delimiters without changing the mathematical content."`
  
  So the statement is a cleaned extraction/paraphrase, **not verbatim**; it does not reproduce Shallit's exact wording, and it adds "under a nonerasing morphism" while dropping the "pattern is non-empty" clause (both implicit in the original definitions). **It is acceptable as a summary but must not be cited as the verbatim problem.**
- The dataset card repeatedly states the literature assessments are machine-generated: "*Caveat:* classifications and summaries are machine-generated research aids, not peer-reviewed results"; "The OWR literature assessments are dated curation aids, not peer review. Status and source claims should be independently verified before citation."
- **The public website is stale and currently wrong**: it shows "Literature Review — Checked 2026-08-21 — Open — *The finite-alphabet infinite-word sum-square avoidance problem is still open; the literature records no construction or impossibility proof for the stated general form*" — that sentence belongs to a different problem (Shallit's Problem 47 / sum-square avoidance). The dataset JSON has a corrected `literature_assessment`: "Removed the additive-square/sum-square-avoidance note: it belongs to Shallit's Problem 47, represented by OWR-4425-018. This record is Problem 38…". This confirms the entry is curated by an automated pipeline and that its first literature triage was mismatched.
- A HuggingFace discussion (#4, "Status updates for UnsolvedMath entries…") by user **`AlperTheKing` (Alper Ferudun)** on 2026-09-27…10-27 contains status updates for many entries, including (event 533, 2026-10-20) an announcement of the very Ferudun preprint under discussion here. It also contains an update (event 162) about Problems 39/40 of the same OWR report that independently confirms the printed page range pp. 2232–2233.
- The dataset still classifies `OWR-4425-012` as **open** as of this verification (updated 2026-09-28, before the preprint's 2026-10-20 release). The dataset is **not** evidence that the problem is open or solved; the workspace's caution ("不能仅凭题库状态判断问题是否开放") is correct.

---

## 3. The Ferudun preprint: real, unrefereed, and exactly as the workspace describes

### 3.1 Bibliographic verification (all verified)

| Item | Verified value |
|---|---|
| Title | "When Can Patterns Characterise Fractional Powers? On a Question of Shallit" |
| Author | **Alper Ferudun** (Zenodo creator: `Ferudun, Alper`; affiliation **Mercury Software GmbH**; footnote email `alper@mercurycodelab.com`, GitHub `AlperTheKing`) |
| Date | **20 October 2026** (Zenodo: Published October 20, 2026, version 1.0) |
| Venue | **EulerSolve Research Papers** — a personal preprint site, "Unrefereed preprint" |
| DOI | [10.5281/zenodo.23486814](https://doi.org/10.5281/zenodo.23486814) — **resolves** to Zenodo record 23486814; the DOI metadata title/author match |
| Files | paper PDF (155.7 kB, 12 pages), source zip (134.6 kB), verification report (15.1 kB), all downloaded and inspected |
| License | CC BY 4.0 |
| Peer review | **None.** Paper: "This is an unrefereed note."; Zenodo description: "Unrefereed preprint released for independent mathematical scrutiny. Publication on Zenodo does not constitute peer review." |
| AI disclosure | Yes, explicit: "AI-assisted tools supported research, computation, proof development, and manuscript preparation." §7: three independent **AI-assisted** verification runs (no human refereeing). |
| Indexing | Not on arXiv; no Crossref/OpenAlex/Semantic Scholar record found for the paper (only the Zenodo DOI). Zenodo search by title did not surface it as a top hit (background noise), but the record is directly accessible. |
| URLs | [paper page](https://eulersolve.org/papers/owr-4425-012/), [PDF](https://eulersolve.org/papers/owr-4425-012/paper.pdf), [Zenodo](https://zenodo.org/records/23486814) |

**Verdict on the venue.** `eulersolve.org` is **not** a scientific journal or a peer-reviewed repository. Its About page (https://eulersolve.org/about/) says: "**Alper Ferudun** — Founder & CEO, Mercury Software … EulerSolve started as a home for my Project Euler solutions and has grown into the place where I also publish my mathematical research papers." It hosts **474 "research papers"**, most labelled "Complete proof"/"Complete negative answer"/"Complete counterexample" for UnsolvedMath/OWR/AIM entries, all unrefereed and AI-assisted. So: **real, not fabricated, but a one-person AI-assisted preprint operation with no independent peer review.** Treat Ferudun's theorems as unrefereed claims (the workspace does exactly this).

### 3.2 The abstract, verbatim (extracted from the PDF)

> "Shallit asked (Problem 38 in Oberwolfach Reports 7 (2010)) whether, for a real number α > 1 that is not an integer, there is a set P of patterns, finite or infinite, such that a word contains an α-power, that is, a factor which is an exact p/q-power with p/q ≥ α, if and only if some factor of the word matches a pattern of P. If one set P must serve words over every finite alphabet, as in the source's example of overlaps, the answer is negative for every non-integer α > 1. For a fixed alphabet of s letters, where P may depend on the alphabet, we show: over two letters such a set exists if and only if α < 2; over s ≥ 3 letters it exists if and only if α ≤ 1 + 1/s, for every non-integer α > 1 outside the window 2 − 2⁻¹⁶ < α < 2, which remains open; over one letter it always exists. Such a set exists if and only if the words of critical exponent at least α are closed under nonerasing morphisms, so a negative answer is certified by a word x and a nonerasing morphism σ with ce(x) ≥ α > ce(σ(x)). The negative answer in the universal reading is a short elementary argument, possibly folklore, in which the alphabet grows as α approaches an integer; the source reports that Currie and Cassaigne suggested ways to show impossibility for restricted ranges of α, and we found no write-up of their arguments. The fixed-alphabet results use the Thue–Morse word and its gap words. Three lemmas on explicit binary words and 29 explicit ternary certificates (covering 5/3 < α ≤ 2 − 2⁻¹⁶) are finite statements decided by exact integer computation, each reproduced by several independent programs; all infinite families are treated by proofs. This is an unrefereed note."

### 3.3 The theorems the workspace attributes (verbatim)

> **Theorem 1.2 (reading (U)).** "For every non-integer α > 1 there is no set of patterns as in Problem 1.1 that works for words over all finite alphabets."

> **Theorem 1.3 (readings (F_s)).** "Let α > 1 be a non-integer real number and Σ an alphabet of s letters. A set P of patterns such that a word x ∈ Σ* has an occurrence of an α-power if and only if some factor of x matches a pattern of P
> (a) exists for every α if s = 1;
> (b) exists if and only if α < 2, if s = 2; one can take P = {xx, xyx} for α ≤ 3/2 and P = {xx} for 3/2 < α < 2;
> (c) exists if and only if α ≤ 1 + 1/s, if s ≥ 3 and α ∉ (2 − 2⁻¹⁶, 2); one can take P = {xx, xyx}.
> For s ≥ 3 and 2 − 2⁻¹⁶ < α < 2 the question remains open."

Table 1 of the preprint states the answer in both readings: s=1 every α; s=2 `1<α<2` yes, every non-integer α>2 no; s≥3 `1<α≤1+1/s` yes, `1+1/s<α≤2−2⁻¹⁶` and every non-integer α>2 no, `2−2⁻¹⁶<α<2` **open**; all alphabets (U) never.

Key instrument (also used by the workspace):
> **Lemma 2.2 (closure criterion).** "…There is a set P of patterns such that, for every x ∈ Σ*, x ∈ L_α if and only if some factor of x matches a pattern of P, if and only if σ(L_α) ⊆ L_α for every nonerasing morphism σ : Σ* → Σ*."
> **Corollary 2.3.** A certificate "(x, σ)" with `ce(x) ≥ α > ce(σ(x))` rules out α over Σ, over every larger alphabet and in reading (U).

### 3.4 The remaining-open window (the crucial fact)

- Theorem 1.3(c) as quoted: "For s ≥ 3 and **2 − 2⁻¹⁶ < α < 2** the question remains open." `2 − 2⁻¹⁶ = 2 − 1/65536 ≈ 1.9999847412109375`.
- §7 "Scope and priority": "The note answers it negatively in reading (U) (Theorem 1.2) and, for a fixed alphabet, completely for one and two letters and for s ≥ 3 letters outside the window (2 − 2⁻¹⁶, 2) (Theorem 1.3); **the window stays open**."
- §1.3: "The open window remains because these certificates form an infinite sequence of which only finitely many have been computed (**Remark 6.2**)."
- Proposition 6.1(b) covers `5/3 < α ≤ 2 − 2⁻¹⁶` by 29 explicit ternary certificates with `N_i ∈ {2^j (2≤j≤16), 3·2^j (1≤j≤14)}`, i.e. `N = 4, 6, 8, 12, 16, 24, 32, …, 65536`.
- Remark 6.2 explains the window could be closed if a certain statement about factors of words derived from the Thue–Morse word held for all `N`; the author "ha[s] no proof"; a Walnut proof "might close the window, but we have not tried."
- Remark 6.3: two further certificates (`N = 98304, 131072`) would shrink the window to `(2 − 2⁻¹⁷, 2)`, but those are not claimed in the theorem; the paper keeps `2 − 2⁻¹⁶`.
- **Therefore the workspace's descriptions are exact**: root `证明.md` line 17 — "允许先固定字母表时，该文明确留下 s≥3 且 2−2⁻¹⁶<α<2 的情形"; `完整证明.md` line 19 — "已回答跨字母表版本，也得到了表中除 s≥3 且 2−2⁻¹⁶<α<2 之外的分类"; `复核报告.md` line 12 — "该范围是 s≥3 且 2−1/65536<α<2".

### 3.5 Do Ferudun's theorems support every attribution the complete version makes?

The complete version (`完整证明.md` line 19 and inline notes) attributes to Ferudun: universal answer (Thm 1.2), the table except the window (Thm 1.3), Section 6's short certificates (Prop 6.1), and parts of Section 11 (Prop 4.3, Prop 5.6 with the k=2 example) plus Prop 3.1 (direct universal proof). We checked each:

- **Prop 6.1 reuse — verified literally.** Ferudun Prop 6.1(a): "x = aba and σ(a)=a, σ(b)=bc, σ(c)=c give … ce(x)=3/2, ce(σ(x))=4/3; x = abacaba and σ(a)=a, σ(b)=b, σ(c)=cbc give … ce(x)=7/4, ce(σ(x))=3/2. So every α ∈ (4/3, 7/4] is ruled out." Prop 6.1(b): `x_N = u_N c u_N` built from the gap words, `σ0(a)=a, σ0(b)=bc, σ0(c)=bac`, `ce(x_N)=2−1/N_i`, `ce(σ0(x_N))=2−1/N_{i−1}`, ruling out `(2−1/N_{i−1}, 2−1/N_i]` and hence `(5/3, 2−2⁻¹⁶]`.
  The workspace's Section 6 table is the same certificate chain truncated at `N=32`: e.g. row `N=6`, `W=02101`, `x=W2W=02101202101`, `f_3=(0,12,102)` is exactly Ferudun's `x_6` (from `E=H2=202101` → `c·acbab`, so `x_6 = acbabcacbab`; rename a=0,b=1,c=2 → `02101202101`) with `σ0` read as `0→0, 1→12, 2→102`. Rows `N=2,4` are the two Prop 6.1(a) examples (up to a harmless renaming of image letters: the workspace's `f_1=(0,1,12)` gives image `0120` instead of Ferudun's `abca`; same critical exponents). Rows N=6..32 exhibit the intervals `(7/4, 11/6]`, `(11/6, 15/8]`, `(15/8, 23/12]`, `(23/12, 31/16]`, `(31/16, 47/24]`, `(47/24, 63/32]` — exactly Prop 6.1(b)'s chain. **The statement "第 6 节采用该预印本命题 6.1 的小例子" is correct** (and the root version says "复用").
- **Section 11, case 2 — verified literally.** Ferudun Prop 5.6 proof (§5): "…the certificate x = 00100100, σ(0) = 0, σ(1) = 101101, with σ(x) = 001011010010110100, ce(x) = 8/3 and ce(σ(x)) = 9/4, covers (9/4, 8/3]." The workspace's Section 11 case 2 uses exactly `u=001`, `f(0)=0`, `f(1)=101101`. ✓
- **Section 11, case 1 — verified as "the same idea".** Ferudun Prop 4.3: `x=(01)^k 0`, `σ_n(0)=0`, `σ_n(1)=μ^n(0)` with its first letter deleted; `ce(x)=k+1/2`, `ce(σ_n(x))=k+2^{−n}`; rules out `(k, k+1/2]`. The workspace's case 1 (`0<β≤1/2`, `u=01`, `f(0)=0`, `f(1)=z` with `U=0z` a `C_3` word) covers the same interval with a more flexible choice of `z`; the paper says it "采用 Ferudun 命题 4.3 的思路" — accurate. Note: mathematically this whole case is **redundant** w.r.t. Ferudun's Theorem 1.3(b).
- **Section 12 — Prop 3.1 / Thm 1.2.** The direct proof with `x=(a_1…a_q)^k a_1…a_r` and `σ(a_q)=a_q…a_N` is exactly Ferudun's Prop 3.1 + proof of Thm 1.2. The workspace says so. ✓
- **Universal answer in the complete version's table** = Ferudun Thm 1.2. ✓
- **s=1 positive, s=2 positive/negative, s≥3 α>2 negative** = Ferudun Prop 4.1(a),(b),(c), Prop 4.3, Prop 4.4, Prop 5.6 / Thm 1.3. ✓ (The workspace even acknowledges this in the root `证明.md` line 203: "也不把 α>2、二元或一元字母表的**既有分类**列为本文件的形式化结果" — i.e. it calls them *existing* classifications.)

### 3.6 Minor metadata/quality flags (not fabrications)

1. The task brief abbreviates the author as "**A**. Ferudun"; the actual forename is **Alper** (the workspace uses the full name). Full citation: Alper Ferudun.
2. Zenodo's "Authors/Creators" display on the record page shows the affiliation "Mercury Software GmbH"; the structured metadata is `Ferudun, Alper` with affiliation Mercury Software GmbH — consistent, not a discrepancy.
3. eulersolve's citation line: "Alper Ferudun, …, EulerSolve Research Papers, OWR-4425-012, 2026. https://doi.org/10.5281/zenodo.23486814" — accurate.
4. The paper is **not peer-reviewed**, is **AI-assisted**, and its "verification" consists of **AI-assisted** self-audits (three runs) — stated in the paper and the Zenodo verification report. It should never be cited as a peer-reviewed result.
5. Ferudun's own claims are carefully hedged: universal result "may coincide with the ideas of Currie and Cassaigne … or be folklore; we claim no priority"; "a search that finds nothing is not a proof of novelty."

---

## 4. Prior art and novelty search

### 4.1 What is standard/known in the construction

- **Leech's word / morphism is real prior art (1957).** Confirmed by three independent sources:
  - The workspace's cited slides (L. Bulteau, V. Jugé, S. Vialette, "Words whose factors are not shuffled squares", TCS seminar 2023), **page 21**: "Corollary (Thue, 1906; Leech, 1957): The 13-uniform Leech morphism L defined by L(0) = 0121021201210, L(1) = 1202102012021, L(2) = 2010210120102 is square-free. Thus, the infinite fixed point of L starting with 0 is square-free." ✓ URL [https://www-igm.univ-mlv.fr/~juge/slides/seminars/tcs-2023.pdf#page=21](https://www-igm.univ-mlv.fr/~juge/slides/seminars/tcs-2023.pdf#page=21).
  - **OEIS A337005**: "Leech's order 13 uniform cyclic squarefree word", with exactly these three images, e.g. `%S 0,1,2,1,0,2,1,2,0,1,2,1,0,…`. URL [https://oeis.org/A337005](https://oeis.org/A337005).
  - Shallit's talk slides ("The Logical Approach to Automatic Sequences", [linz3b.pdf](https://cs.uwaterloo.ca/~shallit/Talks/linz3b.pdf), p. 11): "Example: the Leech sequence: 0 → 0121021201210; 1 → 1202102012021; 2 → 2010210120102. This sequence avoids (15/8)+ powers and has infinitely many (15/8)-powers." And [allou2.pdf](https://cs.uwaterloo.ca/~shallit/Talks/allou2.pdf), p. 30: "Leech [1957] showed that the fixed point l of the morphism … is squarefree. We used our method to compute the critical exponent of this word. **It is 15/8.**"
  So the workspace's citation of the Leech substitution is **correct**, and the substitution itself is prior art — only its new use (with the added 31-letter third image and the gap-lifting `G_11 → G_27`) would be new.
- **Thue–Morse word, gap words, Thue's square-free ternary word, Dejean's theorem** — all classical (used by Ferudun; correctly described as classical). Fine–Wilf is classical. The **closure criterion** (pattern sets ↔ morphism-closure of the α-power set) is elementary and is presented by Ferudun without a priority claim; it may be folklore.
- The positive cases `P={xx,xyx}` (α≤1+1/s) and `P={xx}` (3/2<α<2, binary) are elementary pigeonhole/Dejean arguments (Ferudun Prop 4.1). Not new.

### 4.2 Is the fixed-alphabet classification already published?

- **Peer-reviewed literature: no.** The only source stating the full fixed-alphabet classification is Ferudun's **unrefereed 2026 preprint** (Theorem 1.3), and it explicitly leaves the window open. We checked:
  - **OpenAlex** (work for the OWR report, [W2062558109](https://api.openalex.org/works/W2062558109), DOI 10.4171/owr/2010/37, 4 citations): citing works are (i) "Reconstructing Words from Right-Bounded-Block Words" (2020), (ii) "On the k-binomial equivalence of finite words…" (2021), (iii) "An alternating antimorphic Fine–Wilf theorem" (Zenodo 2026, Kriebel), (iv) "A sequence over an integer alphabet of size 8 with all nonzero shifted Hankel determinants" (arXiv 2612.10148). **None concern pattern characterisation of fractional powers**; Ferudun's own list of citing works matches this.
  - **Semantic Scholar**: no record for DOI 10.4171/OWR/2010/37.
  - **Crossref**: no record of the Ferudun preprint (Zenodo-only), no journal article on this question.
  - **arXiv API**: queries for "fractional powers" + pattern, "alpha-power" + pattern, and patterns/characterisation return only unrelated papers (fractional powers of operators, ergodic theory, etc.).
  - **Web search** (10+ queries: "Shallit problem 38", "Oberwolfach problem 38", "pattern characterization of fractional powers", "nonerasing pattern languages", "α-power-free patterns", "fixed alphabet pattern characterization", "2-1/27", "2−1/27", "2-2^-16", etc.): no prior paper or blog resolving any part of Problem 38. The UnsolvedMath dataset's own (machine-generated) triage says "no resolution … is established"; the dataset has not been updated to solved for this record even after Ferudun's preprint (it remains "open", consistent with the window being open).
  - The dataset entry's "Sources checked" cite Au–Robertson–Shallit (van der Waerden/avoidability) — unrelated.
- **Caveat:** Google Scholar has no public API accessible here (we used web_search); zbMATH was not queried successfully; some preprints may be unindexed. Absence of evidence is not proof, but the search is consistent with the workspace's own "查新边界".

### 4.3 Are the specific new constructions found elsewhere?

- **The 31-letter third image** `F(2) = 2010210120212012102120210120102` (and the whole L/F gap-lifting construction) — exact-string web searches returned **no matches** in any mathematical source. (The two 13-letter images are the well-known Leech images; only the 31-letter image is new.)
- **`"2 − 1/27"` / `"2-1/27"` in connection with patterns/critical exponents** — no matches; the only relevant hits are Ferudun's `2 − 2⁻¹⁶` window.
- **The binary construction `σ(0)=01, σ(1)=100100110110`, `σ∘μ`, `μ(0)=01, μ(1)=10`** — exact-string searches found no match; the related Ferudun binary certificates are different (`μ^n(0)` minus first letter; `A=001, B=010010011` gap-word construction).
- **Conclusion:** within the searchable web, the workspace's Section 2–5 Leech construction appears **new**, and its Section 10–11 binary constructions appear to be **new constructions for an already-known result**. Confidence: medium-high (absence of evidence; not peer-reviewed; not independently verified; the environment's web contains a large AI-generated 2026 preprint ecosystem that may hide unindexed work).

### 4.4 What is genuinely new vs. not (summary table)

| Content of `完整证明.md` | Status relative to prior art |
|---|---|
| Universal (one P for all alphabets) negative answer, all non-integer α>1 | **Ferudun Thm 1.2** (unrefereed); explicitly "possibly folklore", Currie/Cassaigne idea in Shallit's Remark. Not new; workspace re-proves it. |
| s=1: yes for all α; s=2: iff α<2; s=2, α>2: no | **Ferudun Prop 4.1, 4.3, 5.6 / Thm 1.3.** Not new; workspace re-proves (with its own alternative binary construction). |
| s≥3, α>2: no | **Ferudun Prop 4.4** (computer-free), also Prop 5.6 + Cor. 2.3. Not new. |
| s≥3, 1+1/s<α≤4/3: no | Known/covered by Ferudun Prop 4.5 (certificates) / Prop 4.1(b) for positive side; workspace gives a simpler elementary counterexample. Essentially elementary, not a new theorem. |
| s≥3, 4/3<α≤63/32: no | **Ferudun Prop 6.1(a)+(b) certificates**, re-verified locally. Not new. |
| s≥3, **2−2⁻¹⁶<α<2** (the open window) | **NEW** (to the extent the construction and proof are correct): Leech L (13-uniform) + F (third image length 31), gap lifting `G_11→G_11` and `G_11→G_27`, length lemma covering `(2−1/27, 2) ⊃ (2−2⁻¹⁶, 2)`. The only genuinely new mathematical content. |
| Empty/infinite alphabets | New but trivial/outside the original problem (original: non-empty finite alphabet); elementary. |
| "Fully formalized in Lean" | Not verifiable by this literature check (separate Lean-verification track). |

### 4.5 What the literature says about (i) fixed alphabet, (ii) α≥2, (iii) universal reading, (iv) finite obstructions

- **(i) fixed alphabet, s≥3, 1<α<2:** Only Ferudun (unrefereed) states a partial classification; the top window was open; nothing peer-reviewed found.
- **(ii) α≥2:** For non-integer α>2, Ferudun's Thm 1.3 says NO for one fixed alphabet of s≥2 (s=2 by Prop 4.3+5.6; s≥3 by Prop 4.4). This uses Thue–Morse / gap-word constructions. No peer-reviewed source found; no other source found. The workspace's Sections 9–11 are an alternative.
- **(iii) universal reading:** Ferudun Thm 1.2 gives the negative answer for all non-integer α>1 (short growing-alphabet argument, possibly folklore/Currie–Cassaigne). Shallit's Remark itself says Currie and Cassaigne "suggested ways to show this is not possible, at least for some restricted ranges" — so the universal reading was expected to be false already in 2010. No write-up located.
- **(iv) finite obstructions N=2,4,6,…,32 or the [4/3,2) coverage:** These are Ferudun's Prop 6.1 certificates, adopted (for N up to 32) and re-verified by the workspace; they are not in any earlier published source we could find.

---

## 5. Assessment of the claimed theorem, the papers' self-description, and the original question

### 5.1 (a) Is the claimed theorem new?

- **As a statement: no, not fully.** The complete fixed-alphabet classification (s=1 always; s=2 iff α<2; s≥3 iff α≤1+1/s outside the window; universal negative) is **identical to Ferudun's Theorem 1.2 + 1.3** minus the window; Ferudun's preprint is public (2026-10-20) and the workspace was dated 2026-12-12. The workspace itself says this in both versions.
- **The genuinely new part is the window proof** `s≥3, 2−2⁻¹⁶<α<2`, via an infinite Leech-based construction covering `(2−1/27, 2)`. No prior source for that was found; the 31-letter image and the gap-lifting argument appear new in the searchable literature.
- **Confidence: high** on the "only the window is new" judgment; **medium-high** on "the window proof is not in the literature" (absence of evidence, unrefereed, search limits). Whether the window proof is **correct** is outside this task (Lean formalization is a separate verification track; the literature says nothing against it, and the construction reuses only classical Leech/Thue–Morse facts).

### 5.2 (b) Does the workspace correctly represent the state of the art?

**Yes, essentially accurately, in both versions.**
- Root `证明.md`: distinguishes universal vs fixed-alphabet readings correctly; states Ferudun's universal negative answer; states Ferudun leaves `s≥3, 2−2⁻¹⁶<α<2` open; claims as its main contribution the Sections 2–5 construction covering `(2−1/27, 2)`; says the short examples of Section 6 are Ferudun's Prop 6.1; says the classification theorem is formalized from definitions (not assuming Ferudun's theorems); explicitly says "这里不主张首次解决跨字母表的统一版本，也不把 α>2、二元或一元字母表的既有分类列为本文件的形式化结果" (line 203). All of this matches our findings.
- `完整证明.md`: line 19 accurately summarises Ferudun ("已回答跨字母表版本，也得到了表中除 s≥3 且 2−2⁻¹⁶<α<2 之外的分类"), attributes Sections 6 and 11 to/adapted from Ferudun (Prop 6.1, Prop 4.3, Prop 5.6 k=2, Prop 3.1, Thm 1.2), and the closing paragraph limits its claims to "第 2–5 节的缺口证明和第 10–11 节的具体替换构造 … 不主张首创整题结论" — consistent with the literature.
- Small nits: (i) the complete version's headline table can read as if the full classification is the paper's theorem; the closing disclaimer mitigates this and should be kept prominent; (ii) the "2011" vs "2010" of the OWR issue (dataset wording) is inherited from the dataset; (iii) the root version's phrase "本次通过本地数据集镜像定位" could not be independently reconstructed (website fetch worked for us; a Vercel checkpoint page exists in `work/`) — immaterial.
- **Nothing material in `证明.md` misrepresents the state of the art.** The one interpretive point worth stating: the *original* OWR problem does not fix a reading; the fixed-alphabet reading is a choice (Ferudun's contribution to sharpen it), not the literal mandate of Problem 38. The complete version addresses both readings; the root version addresses the fixed-alphabet one and explicitly does not claim the universal one.

### 5.3 (c) Are any citations fabricated or misattributed?

**No fabricated core citation was found.** Verified real and correctly described:
- Shallit's OWR text, page numbers, problem number, DOI, MFO URL ✓ (two publisher copies);
- UnsolvedMath dataset + entry `OWR-4425-012` ✓ (exists; but statement is a machine-cleaned paraphrase, website literature review stale/wrong — see §2);
- Ferudun preprint: author, title, date, DOI, exact content, unrefereed status ✓; the attribution of Prop 6.1, Prop 4.3, Prop 5.6, Prop 3.1, Thm 1.2 is exact ✓;
- Leech 13-uniform substitution and the cited slides page 21 ✓ (also OEIS A337005, Shallit's talks);
- eulersolve.org and the Zenodo DOI are real ✓.

**Flags (quality, not fabrication):**
1. **eulersolve.org is not a scientific venue** — it is the author's personal AI-assisted preprint site (474 papers, no peer review). Any reliance on its theorems must be labelled "unrefereed preprint".
2. The **UnsolvedMath website page is inconsistent** with the dataset: it still shows the wrong (sum-square) literature review dated 2026-08-21, which the dataset JSON replaced on 2026-09-28. Do not cite the website's "Literature Review" text.
3. The **dataset statement is not verbatim** (`source_checked: false`); do not cite it as the original problem.
4. The OWR report's title is **"Mini-Workshop: Combinatorics on Words"**, not "Combinatorics and Algorithmics of Strings" (task premise corrected).
5. The preprint's window is `2−2⁻¹⁶`, i.e. `2−1/65536` — the two forms in the workspace are the same number; no inconsistency.

### 5.4 (d) Does the work fully answer the original OWR problem?

- **Universal reading (one P for all finite alphabets):** the answer is NO for every non-integer α>1. This was **already established by Ferudun (Thm 1.2)** and is described by both Shallit's Remark (Currie/Cassaigne ideas) and Ferudun as elementary/possibly folklore. The workspace re-proves it (and derives it from the classification); it adds no new result here. So: original problem, universal reading — **answered, but not newly** (prior unrefereed source; likely folklore).
- **Fixed-alphabet reading:** the complete version's answer (s=1 yes; s=2 iff α<2; s≥3 iff α≤1+1/s, with negative for α>1+1/s including α>2) is **Ferudun's classification plus the newly proved window**; if Sections 2–5 are correct, it fully answers the fixed-alphabet reading. The new part is only the window; the rest is re-proved/certified from prior work. **Confidence: high on the literature decomposition; correctness of the new part is not assessed here.**
- **Original OWR problem as literally stated:** because the alphabet reading is unspecified, "fully answering" requires choosing a reading. The complete version answers both; the root version answers only the fixed-alphabet, `s≥3, 1<α<2` case and says so. In no reading does the workspace's contribution amount to "the first solution of the whole problem": the universal reading and most of the fixed-alphabet table predate it in an unrefereed preprint (2026-10-20), and the only new content is the top window.
- **Bottom-line recommendation for the Lead's write-up:** describe the work as *"a new, Lean-formalized proof of the last open window `s≥3, 2−2⁻¹⁶<α<2` of Shallit's Problem 38 in the fixed-alphabet reading, combined with re-verified versions of prior (unrefereed, Ferudun 2026) and elementary results to give the full fixed-alphabet classification; it does not claim first solution of the whole problem, and the universal reading is known."* This is exactly what the complete version's own disclaimer says, and it is consistent with the literature.

---

## 6. What could and could not be verified / limitations

**Verified directly** (files saved in `_team/lit/`):
- MFO PDF `OWR_2010_37.pdf` (438,507 bytes, 50 pages) and its extracted text; EMS publisher copy of the same report (50 pages, identical text).
- UnsolvedMath record via HuggingFace datasets-server `filter` API + `owr_statement_audit.json` + dataset card + website page + discussions API + discussion #4 JSON.
- Ferudun paper PDF (12 pages), Zenodo record API, Zenodo verification report, source zip; DOI resolution page; eulersolve paper page and About page.
- Bulteau–Jugé–Vialette slides (96 pages; page 21 found), OEIS A337005, Shallit's Linz and "allou2" slides (Leech value 15/8).
- OpenAlex work + citations for the OWR report DOI; Semantic Scholar/Crossref/arXiv lookups; web searches.

**Not verifiable here:**
- Independent human peer review: none exists for Ferudun's preprint; none for the workspace's.
- The workspace's Lean formalization and machine-checked claims (separate track; out of scope).
- Google Scholar (no API) and zbMATH (not successfully queried): results are from web_search + OpenAlex/Crossref/arXiv/Semantic Scholar. Part of the web ecosystem is obviously AI-generated 2026 preprint material (eulersolve.org: 474 papers, many "complete proof" claims; UnsolvedMath: machine-curated), so "no prior art found" must be read with that caveat.
- Whether Currie and Cassaigne's "ways" were ever written up: we found no write-up, matching Ferudun's and the dataset's searches.
- Whether the workspace's new window proof is mathematically correct — outside this task; note it is unrefereed and not independently checked in the literature.

---

## 7. Source URLs (all fetched and read unless noted)

1. OWR report 37/2010 (MFO PDF): https://publications.mfo.de/bitstream/handle/mfo/3196/OWR_2010_37.pdf?sequence=1 — handle record: https://publications.mfo.de/handle/mfo/3196
2. OWR report 37/2010 (EMS serial article file, second copy): https://ems.press/content/serial-article-files/46296
3. EMS abstract page: https://dev.ems-ph.org/journals/show_abstract.php?issn=1660-8933&vol=7&iss=3&rank=9
4. UnsolvedMath dataset: https://huggingface.co/datasets/ulamai/UnsolvedMath ; record page: https://www.unsolvedmath.com/problems/OWR-4425-012 ; discussions: https://huggingface.co/datasets/ulamai/UnsolvedMath/discussions/4
5. Ferudun preprint: paper page https://eulersolve.org/papers/owr-4425-012/ ; PDF https://eulersolve.org/papers/owr-4425-012/paper.pdf ; DOI https://doi.org/10.5281/zenodo.23486814 ; Zenodo record https://zenodo.org/records/23486814 ; about https://eulersolve.org/about/
6. Leech substitution: https://www-igm.univ-mlv.fr/~juge/slides/seminars/tcs-2023.pdf#page=21 ; https://oeis.org/A337005 ; https://cs.uwaterloo.ca/~shallit/Talks/linz3b.pdf ; https://cs.uwaterloo.ca/~shallit/Talks/allou2.pdf
7. OpenAlex: https://api.openalex.org/works/W2062558109 and https://api.openalex.org/works?filter=cites:W2062558109
8. Ferudun's own statement of scope (HF discussion): https://huggingface.co/datasets/ulamai/UnsolvedMath/discussions/4 (event 533, 2026-10-20)

---

## 8. Local evidence files (in `_team/lit/`)

| File | What it is |
|---|---|
| `OWR_2010_37.pdf`, `OWR_2010_37.pdf.txt` | Original MFO report PDF + extracted text (Problem 38 at text lines 1499–1504) |
| `ems_article`, `ems_article.txt` | Second (EMS) copy of the report + text |
| `eulersolve_owr-4425-012.pdf`, `eulersolve_owr-4425-012.pdf.txt` | Ferudun preprint PDF + text (Theorem 1.2/1.3, Prop 3.1, Prop 6.1, Remark 6.2, Scope) |
| `zenodo_23486814.json`, `doi_resolve.html` | Zenodo record metadata; DOI resolution page |
| `ferudun_verification_report.md`, `ferudun_source.zip` | Ferudun's own 15 kB verification report and source archive |
| `hf_dataset.json`, `hf_owr_statement_audit.json`, `hf_record_owr4425012.json`, `hf_README.md`, `hf_disc4.json` | UnsolvedMath dataset metadata, statement audit, the full record, dataset card, and the author's HF discussion posts |
| `juge_tcs2023.pdf(.txt)` | Bulteau–Jugé–Vialette slides (Leech morphism p. 21) |
| `shallit_linz3b.pdf(.txt)`, `shallit_allou2.pdf(.txt)`, `oeis_A337005.html` | Leech word / critical exponent 15/8 corroboration |
| `openalex_doi.txt`, `arxiv_*.txt`, `crossref_title.txt` | Prior-art API searches |
| `fetch.py`, `extract.py`, `dl_*.py`, `pdftext.py` | Scripts used (TLS workaround, pypdf extraction) |

*End of report.*
