# Independent verification report — Sections 8–12 of `Shallit38/完整证明.md`

Verifier: math-complete (independent re-derivation; no reuse of `Shallit38/check_binary.py`)
Date: 2026-12-12
Scope: new mathematical content of `Shallit38/完整证明.md` Sections 8–12 (lines 182–291),
writing-vs-claim consistency, comparison with root `证明.md`, and fit to the original
Oberwolfach Report 37/2010 Problem 38.

## VERDICT

**Sections 8–12 are mathematically CORRECT as written.** No FATAL, no GAP found.
The complete classification is fully proved (given Sections 1–7, which others verified),
and it **matches the actual original problem on both quantifier readings**:

* fixed finite alphabet of size s — table: s=1 all non-integer α>1; s=2 iff 1<α<2;
  s≥3 iff 1<α≤1+1/s (all for non-integer α>1);
* one pattern set universal over all finite alphabets — NO for every non-integer α>1;
* infinite alphabet — NO for every non-integer α>1; empty alphabet — YES (empty P).

The non-integer restriction is not a silent gap: the original problem explicitly says
"noninteger real α>1". (For completeness I note that integer α=n≥2 would be trivially YES
even in the universal reading, via the single pattern X^n; the paper is right to exclude them
only because the problem does.)

Empirical scale: **≈1,037,000 exact-arithmetic assertions, 0 failures**, plus step-by-step
checking of every inequality used in the arbitrary-length arguments. All scripts are in this
directory and reproduce the results.

## How verified (independent scripts, exact `fractions.Fraction` throughout)

Definitions were re-implemented from the writeup's Section 1, not from Lean:
`H_α(x)` iff ∃ i,p,ℓ≥1 with i+p+ℓ≤|x|, x[i:i+ℓ]=x[i+p:i+p+ℓ], p+ℓ ≥ αp; a match is a
contiguous factor h(p) under a non-erasing morphism. Max-exponent by DP; C_c(U) by direct
periodic check (with a slow brute force cross-check of the fast version).

| script | content | result |
|---|---|---|
| `common.py` | from-scratch definitions, matchers, C_c checker | — |
| `s8.py` | §8 unary + binary positive cases, endpoints, integer-α context | 222,832 checks PASS |
| `s9.py` | §9 identities, criterion (4), exhaustive soundness search, case bounds | 5,056 checks PASS (50 instances of (4)) |
| `s10.py` | §10 table, local checks, lemma, seeds, lemma (5), infinite-step inequalities | 785,499 checks PASS |
| `s10_extended.py` | §10 lemma over *all* C_3 W, larger sizes | 32 (μ) / 24 (H) words, 0 failures |
| `s11.py` | §11 all three cases over sample α and endpoints, incl. β=99/100 | 12,423 checks PASS |
| `s12.py` | §12 universal construction, quantifier logic, infinite/empty alphabets, integer α, table vs Lean `Allowed` | 11,135 checks PASS |
| `compare_versions.py` | root `证明.md` vs `完整证明.md` Sections 1–7 | only formatting/P-vs-p changes |
| `fetch_*.py`, `parse_ferudun.py` | original problem / prior-work corroboration | see §D |

Each script prints `RESULT: PASS`. Run with `python s8.py`, `python s9.py`, `python s10.py`,
`python s10_extended.py`, `python s11.py`, `python s12.py`.

## A. Findings item by item (line numbers in `Shallit38/完整证明.md`)

### §8 s=1 and s=2 positives (lines 182–186) — OK
* s=1 (line 184): unary `a^n` has an α-power iff n≥⌈α⌉ (best witness p=1, ℓ=n−1);
  pattern `X^⌈α⌉` matches exactly the words `a^n` with n≥⌈α⌉: a match is a contiguous
  factor `a^{k⌈α⌉}`, so n≥k⌈α⌉≥⌈α⌉, and for n≥⌈α⌉ take k=1. Verified exhaustively for
  several α (rational >1, including α>2) and all n≤⌈α⌉+5. **OK.**
* s=2, α≤3/2 (line 186): `{XX,XYX}` matches exactly binary words with a repeated letter
  (XX: adjacent equal; XYX: h(X)·h(Y)·h(X)); any repeat is at distance d≤2 inside the first
  min(n,3) letters, giving a factor of length d+1 and exponent ≥3/2. Verified on *all* binary
  words up to length 10 for α=1.1, 6/5, 4/3, 1.49, 3/2; endpoint α=3/2 OK. **OK.**
* s=2, 3/2<α<2 (line 186): `{XX}` ⟺ contains a square. (⇐) exponent 2. (⇒) period p=1 gives
  aa; p≥2 gives length p+ℓ≥αp>3, so length ≥4, and every binary word of length ≥4 contains a
  square (exhaustively confirmed; alternation gives abab). Verified on all binary words ≤11
  for α=1.51, 8/5, 5/3, 1.9, 1.99, 1999/1000. Endpoint α=3/2: `{XX}` alone fails on `aba`
  (exponent exactly 3/2, no square) — the writeup correctly uses `{XX,XYX}` for α≤3/2. **OK.**
* MINOR (not an error): the row s=1 of the table (line 11) says "全部非整数 α>1", though the
  unary positive result actually holds for integer α too; irrelevant to the problem.

### §9 criterion (4) (lines 188–205) — OK
* Identities k=⌊α⌋≥2, β=α−k∈(0,1), δ=1−β=k+1−α (line 190) verified exactly.
* Structural facts verified for random and exhaustive small u (ending in 1) and non-erasing f:
  x=u^k v is u^{k+1} minus its last letter; f(x) is U^{k+1} minus the last |z| letters
  (line 194). Verified in all tested cases.
* C_c(U) (line 196) only constrains periods 0<p<|U|, exactly as used.
* Criterion proof (line 205): p≥R case: any factor length ≤ (k+1)R−|z| and
  (k+1)R−|z|<αR≤αp by δR<|z|; 0<p<R case: C_c gives 3ℓ≤cp hence exponent ≤1+c/3<α.
  Both bounds verified per witness on concrete instances; p=R is covered by the p≥R case.
* Soundness search: over u∈{01,11,001,011,101,111,0001,0101,1001,1101}, 81 non-erasing
  f over {0,1} with images length ≤3, 16 α∈(2,4): **50 instances satisfied all of (4)**;
  every one had x∈H_α and f(x)∉H_α. Also confirmed C_c is not vacuous: a deliberately bad U
  violates C_c and creates an α-power in f(x). **OK.**

### §10 binary periodic construction (lines 207–255) — OK
* Table (lines 211–214) verified: block lengths m=2/14; both images start with the source
  letter; first letters differ (0/1); last letters differ (1/0 for μ; 0/1 for σ∘μ);
  c≥3; L≤3m; max(p+t)=3 (μ) and 41 (H), both ≤3m; four blocks
  suffice for both local assertions ((m−1)+L ≤ 4m−1 and (m−1)+max(p+t) ≤ 4m−1).
* Local checks implemented **exactly** as the algorithm on lines 226–237:
  * μ: **20 starts, 10 distinct keys, 20 comparisons**, no collisions, all comparisons differ;
  * σ∘μ: **140 starts, 80 distinct keys, 1,960 comparisons**, no collisions, all differ.
  These match the claimed counts on line 239 exactly.
* Assertions 1 and 2 independently exercised on 20 random cube-free sources of length 120 per
  row, at *every* position (not just four letters) — no failures. This validates the reduction
  "four source letters / 10 words suffice" of line 218–223.
* **Lemma** (line 216) verified exhaustively by direct C_c computation: for **all** C_3 W with
  2≤|W|≤10 for μ (32 words) and 2≤|W|≤7 for σ∘μ (24 words), C_c(B(W)) holds. Without the C_3
  hypothesis the lemma fails (W=000), so the hypothesis is used. Fast/slow C_c checkers agree.
* Arbitrary-length proof (lines 241–247): every constant and step checked:
  cP/3<L (row 1: 3<4; row 2: 80/3≈26.67<27); ℓ≥t when 3ℓ>cp; p≥P ⇒ ℓ≥L;
  assertion 1 ⇒ equal block offset ⇒ m|p; p=md with 0<d<N; c≥3 ⇒ ℓ>p≥m;
  h=1+⌊(r+ℓ−1)/m⌋>d; first block's last letter and later blocks' first letters lie inside the
  fragments; distinct first/last letters force the h source letters equal; C_3 gives h≤d,
  contradiction. All position/inequality claims verified over the relevant parameter ranges.
* Seeds (line 249): 01,10,010,001,00101101 all satisfy C_3; the described "w³ test" algorithm
  is equivalent to C_3 on all binary words of length ≤7. μ-iteration from 01 gives C_3 words
  starting with 0 for 8 iterations (lengths up to 256). **OK.**
* Length lemma (5) (lines 251–255): verified for **every** n=3..800 and both prescribed last
  letters: constructed W has C_3, ends correctly, N≥2, n<2N, 4N≤3n; induction arithmetic
  n≤2j+1<4M and 8M≤6j≤3n verified for n up to 5000. **OK.**

### §11 three cases cover every non-integer α>2 (lines 257–275) — OK
For all three cases I checked every condition of (4) exactly, then brute-forced the conclusion
(x∈H_α, f(x)∉H_α), and also re-checked the two case bounds per repeat witness.
* Case 1, 0<β≤1/2 (line 261): u=01 (δ|u|=2δ≥1), U=0z from μ-iteration with C_3 and R>1/β,
  f(0)=0, f(1)=z; δR=R−βR<R−1=|z|; 1+c/3=2<α. Verified k=2,3 × β=1/10,1/4,1/3,1/2.
* Case 2, 1/2<β≤2/3 (line 263): u=001, f(0)=0, f(1)=101101, U=00101101 (C_3 verified),
  z length 6, 3δ≥1, δR<4<6; 2<α. Verified k=2,3 × β=11/20,3/5,2/3.
* Case 3, 2/3<β<1 (lines 265–273): n=⌊1/δ⌋≥3, W from (5) ending 0, u=μ(W), f=σ,
  U=(σ∘μ)(W) (C_5 verified via §10), |u|=2N, |z|=12, R=14N; δ|u|=2δN>1 from 1/δ<n+1≤2N;
  δR=14δN≤(21/2)δn≤21/2<12 (uses 4N≤3n); 1+5/3=8/3<α. Verified k=2,3,4 × β=7/10,4/5,
  9/10,19/20, and β=99/100 (n=100, N=64, R=896, |f(x)|=2676: exhaustive max exponent
  2.9866<2.99). Lean's wider bound 14N≤11n also verified.
* Coverage: β∈(0,1) partitioned as (0,1/2] ∪ (1/2,2/3] ∪ (2/3,1), no gaps/overlaps, endpoints
  1/2 and 2/3 assigned; every non-integer α>2 has k=⌊α⌋≥2. **OK.**
* MINOR (clarity only), line 269: the inference "由 n<2N 及 2N 为整数，得 1/δ<2N" compresses
  1/δ<n+1≤2N; correct as is.

### §12 quantifiers, infinite/empty alphabets (lines 277–291) — OK
* Fixed-alphabet merge (line 279): table rows match the Lean predicate `Allowed` exactly
  (s=1 true; s=2 iff α<2; s≥3 iff α≤1+1/s) for non-integer α>1. Endpoints checked; spot-checked
  s=3,4 low-α repeated-letter characterization (used by the positive direction) on all words
  of length ≤6.
* Universal reading (U) — NO for every non-integer α>1:
  * α<2: choose s≥3 with s>1/(α−1) ⇒ 1+1/s<α; the fixed-alphabet negative theorem (sections
    2–7) then refutes any universal P. Arithmetic verified for α=6/5,13/10,17/10,19/10; the
    standard witness a₁…a_s a₁ has max exponent exactly 1+1/s.
  * α>2: the binary counterexample of §11 refutes a universal P (it would have to work on the
    2-letter alphabet). Valid.
  * Direct independent proof (lines 285–289): for 15 α=k+β (k=1,2,3; β∈{1/10,3/10,1/2,7/10,
    9/10}) I constructed q,M and x, f as described: verified q≥1/(1−β), M>max{q,(q−1)/β},
    x∈H_α, f(x)=(a₁…a_M)^k v, all equal letters at distances divisible by M, and exhaustive
    max exponent of f(x) = k+(q−1)/M < α. **OK.**
* Infinite alphabet (line 291): an injective embedding of every finite alphabet plus a left
  inverse gives both power- and match-preservation, so a solution on an infinite alphabet would
  give the same P on every finite alphabet, contradicting (U). Both implications verified
  computationally (witness-level lifting and lowering, 300 random cases; 300 cases for
  injective renaming preserving α-powers). **OK.**
* Empty alphabet: only word is ε, which is not an α-power; empty pattern set matches nothing ⇒
  ε∉H_α and no match. Verified. **OK.**
* Original problem's quantifier structure: the original statement (ascribes the question but
  does not explicitly quantify the alphabet) — both natural readings are answered, so the
  paper's "complete classification" claim is justified. Integer α are excluded by the source
  statement; I verified that for integer n, H_n = {words containing a factor y^n} and pattern
  X^n characterizes it over every alphabet at once (so their exclusion is a statement-level
  restriction, not a mathematical gap).

### Writing vs Lean claims — OK
* `Complete.lean` definitions faithfully match Section 1: `HasPower` (lines 608–610),
  `NE` (613), `Matches` requiring a *contiguous factor* (615–616), `Original` with y^e t,
  t a prefix of y, |y^e t|>|y|, ratio ≥α (978–982), and `bridge` proving equivalence
  (1014–1047). The writeup's definition of α-power matches Ferudun's abstract wording
  ("factor which is an exact p/q-power with p/q≥α").
* §10/§11 Lean statements match the writeup exactly: `Clean c w` = C_c on w^∞ (1337–1339);
  `muGood`/`sigmaGood` = the §10 lemma (1430–1436); `longBlock` = μ-iteration existence
  (1440–1449); `dense` = length lemma (5) (1451–1475); `build`/`yesRep`/`noRep` = criterion (4)
  with 1+c/3<α ⟺ c<3(α−1) (1488–1553); `lower`/`middle`/`upper` = §11 cases 1/2/3
  (1555–1612); `binary` = all non-integer α>2 (1614–1620); `unary` = §8 s=1 (1717–1759);
  `two` = §8 s=2 (1789–1826); `Allowed`/`fixed`/`fixed_finite`/`fixed_no` (1830–1874);
  `universal` (1678–1694); `infinite_no` (1896–1913); `empty_yes` (1915–1926).
* §13 reproducibility claims I could confirm cheaply: no `sorry`/`admit`/`native_decide`/
  `axiom`/`unsafe` in Complete.lean; `Complete.log` has exactly 16 axiom-dependency lines, all
  only `propext`, `Classical.choice`, `Quot.sound`; all referenced files exist
  (verify.ps1, Frontend.lean, complete.ndjson, nanoda/replay/negative/fresh logs,
  environment.txt). (Full kernel replay is lean-audit's remit and was reported positive.)
* MINOR (documentation), line 241: "若 p≥P，表中的常数给出 ℓ≥L" suppresses the check
  cP/3<L; it holds (row 1: 3<4; row 2: 80/3<27) but a reader must verify it. No mathematical
  problem.
* MINOR (documentation): the writeup does not display the check "(m−1)+max(p+t)≤4m−1",
  needed to justify that four blocks are enough for the local checks; it holds.

## B. Comparison with root `证明.md` (Sections 1–7) — no mathematical discrepancy
`compare_versions.py` normalizes both files and diffs Sections 1–7. Differences are only:
display math `\[…\]` vs `$$…$$`; variable name `P` vs `p`; section headings (§3/§7); an added
first paragraph of §1 in the complete version stating the original y^e t definition (this is an
improvement — it matches Lean `SourceAudit.Original` and the problem's wording); a link query
string; and the §7 closing sentence specialized to s≥3, 1<α<2. Both documents say "模式是
变量组成的非空词" (patterns are nonempty words); no reason to suspect a "非空" discrepancy.
The negative formalization additionally allows empty patterns, which is harmless (it is the
stronger statement) and the writeup says so.

## C. Fit to the original Oberwolfach Problem 38
The MFO PDF could not be downloaded from this sandbox (TLS/network block on
publications.mfo.de; web_fetch endpoint unavailable). I did obtain:
1. the curated UnsolvedMath dataset record for OWR-4425-012 (`statement_status:
   corrected_verified`): *"For a noninteger real α>1, does there exist a finite or infinite set
   P of word patterns such that a word x contains an occurrence of an α-power if and only if
   some factor of x matches a pattern in P under a nonerasing morphism?"*;
2. Ferudun's preprint abstract (eulersolve/Zenodo), which quotes the same question ("an exact
   p/q-power with p/q≥α", non-integer α>1, finite or infinite P, nonerasing) and confirms the
   prior state: universal reading negative, binary iff α<2, s≥3 iff α≤1+1/s outside the window
   (2−2^−16,2), one letter always; the window is explicitly left open there.
These are mutually consistent with the writeup's Section 1 and its prior-work paragraph. The
writeup's new window coverage is real: 2−2^−16 ≈ 1.99998474 lies inside the claimed coverage
(2−1/27,2) ≈ (1.962963,2). Proposition-number attributions in §§6,10,11,12 (Ferudun
Prop. 3.1/4.3/5.6/6.1, Thm 1.2) are consistent with the abstract but **not** independently
verified here (PDF text extraction not available); this is a literature/attribution issue only,
not a mathematical one.

## D. Not completed / limitations
* MFO original PDF not fetched (network blocked); problem statement taken from the curated
  dataset transcription + Ferudun abstract, as the task allowed.
* Attribution of individual proposition numbers to Ferudun's preprint not checked (the PDF
  text was not extracted; only the abstract matched).
* Sections 1–7 (negative results for s≥3, 1+1/s<α<2, and the low-α positive direction) were
  treated as established by the other verifiers; §12's universal-reading argument and §11's
  embedding step depend on them, and I checked the dependency logic, not those proofs.
* General statements are for arbitrary real α; my brute-force confirmation of instances used
  rational α and exact arithmetic. The universal statements were checked via the symbolic
  arguments and the verified inequalities, not by enumeration.

## E. Bottom line
* §§8–12: **correct**, no FATAL/GAP; only two MINOR documentation suggestions
  (line 241 implicit constant check; line 269 compressed inequality) and one MINOR table note
  (s=1 row wording).
* Complete classification: **fully proved** (modulo Sections 1–7, verified by others); at most
  two nonempty patterns suffice where the answer is positive; negative results hold for
  arbitrary variable alphabets and arbitrary (even infinite) pattern sets.
* Original Problem 38: **answered**, in both quantified readings, plus infinite/empty alphabets.
* Writing vs Lean: statements match; no discrepancy found.
