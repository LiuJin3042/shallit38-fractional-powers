# Formalisation (Lean 4 / Mathlib)

This directory contains the complete Lean 4 formalisation and the scripts that check it.

## Files

| File | Content |
|---|---|
| `Complete.lean` | **The complete formalisation.** Part I (`Shallit`) is the early development of the $s\ge3$, $1<\alpha<2$ classification; `SourceAudit` formalises the original $y^ey'$ definition and proves it equivalent to the period definition; `Circular` contains the binary construction for non-integer $\alpha>2$, the small-alphabet cases and the complete classification theorems `Circular.fixed`, `fixed_finite`, `fixed_no`, `universal`, `infinite_no`, `empty_yes`. |
| `Shallit.lean` | Earlier (partial) development: the $s\ge3$, $1<\alpha<2$ classification, with the gap-lifting construction. Kept for reference; `Complete.lean`'s Part I contains it verbatim. |
| `StatementAudit.lean` | Supplementary statement-audit file (source definition, equivalent classification/negative statements); subsumed by `Complete.lean`'s `SourceAudit` block. |
| `verify.ps1` | One-command verification (source elaboration with warnings-as-errors, forbidden-token scan, axiom-dependency audit, kernel replay by `leanchecker` and Nanoda). |
| `Frontend.lean`, `nanoda.json` | Exporter and Nanoda configuration used for the independent kernel replay. |
| `check_finite.py` | Independent finite check of the gap certificates, the seed table and the obstruction table. |
| `check_binary.py` | Independent finite check of the binary substitution local certificates. |
| `table_check.py` | Parses the paper and re-derives every numerical table (run from the `paper/` directory or pass the path). |
| `corrupt_test.py` | Negative control: corrupts a copy of the export and confirms Nanoda rejects it. |
| `environment.txt`, `SHA256SUMS.txt` | Exact toolchain/environment and hashes of all release files. |
| `logs/` | Recorded outputs of the release verification run. |

`complete.ndjson` (the archived kernel export, 50.6 MB, SHA-256
`9D692116D16767A92FBB4DA4FA28E967E8980BB1E982FD772878B2E8BF6106BA`) is **not** stored in the git
repository. Download it from the [latest release](https://github.com/LiuJin3042/shallit38-fractional-powers/releases/latest)
into this directory to run the full replay.

## Prerequisites

- Lean 4 toolchain version `4.37.0-rc2` and Mathlib (see `environment.txt`; archive hash
  `255D07C36B57D4A891697BA1B5188EEB52AE632CEF2397B21CA3C492B23322D3`),
- PowerShell (Windows PowerShell 5.1 works for the default mode; PowerShell ≥ 7.4 is needed for
  `-Fresh`),
- Python ≥ 3.8 with the standard library only for the finite checks.

`verify.ps1` locates the toolchain through `-LeanRoot`, which must be a directory containing
`toolchain\bin\lean.exe` and the built Mathlib (`mathlib4\.lake\build\lib\lean`). Pass it explicitly
when the toolchain is not in the default location expected by the script:

```powershell
powershell -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanRoot C:\path\to\math\lean
```

## Quick check (source + axiom audit, no download)

```powershell
powershell -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanOnly -LeanRoot C:\path\to\math\lean
```

Expected final lines:

```
'Circular.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
...
Verified source and all 16 axiom reports.
```

## Full check (kernel replay by two independent checkers)

Place `complete.ndjson` in this directory and run

```powershell
powershell -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanRoot C:\path\to\math\lean
```

Expected (abridged):

```
Complete.lean SHA256 B5755845E9ED7282BF383E71D195525828E6F1E6C3791756D8FBBB52A149C21A
...
Verified source and all 16 axiom reports.
Export SHA256 9D692116D16767A92FBB4DA4FA28E967E8980BB1E982FD772878B2E8BF6106BA
Lean default kernel accepts the solution
...
Checked 10002 declarations with no errors
Both proof checkers accepted the export.
```

The script refuses to proceed if `Complete.lean` or `complete.ndjson` differ from the checked
versions, and it fails if any axiom report is not exactly
`[propext, Classical.choice, Quot.sound]`.

## Fresh re-export

```powershell
powershell -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -Fresh -LeanRoot C:\path\to\math\lean
```

This re-exports the proof from `Complete.lean` with `Frontend.lean` and replays it; the resulting
file is byte-identical to the archived `complete.ndjson` (PowerShell ≥ 7.4 required for
byte-preserving redirection).

## Finite checks (Python only)

Run from this directory:

```powershell
python .\check_finite.py
python .\check_binary.py
```

Both are self-contained and use only the Python standard library.

`table_check.py` re-derives every table printed in the paper by parsing the proof document, and it
expects the document under the name `完整证明.md` in the current directory (which must be
`formalization/`). From the repository root, do

```powershell
Copy-Item .\paper\shallit-38-zh.md .\formalization\完整证明.md
Push-Location .\formalization
python .\table_check.py
Pop-Location
Remove-Item .\formalization\完整证明.md
```

Expected last line: `Printed tables agree with direct block repetition on all factors.`

## What the formalisation states

The theorem statements at the top level of `Complete.lean` are:

- `SourceAudit.bridge : HasPower α x ↔ Original α x` — the period definition used in the
  formalisation is equivalent to the original problem's $y^ey'$ definition, for every real $\alpha$
  and every word.
- `Circular.fixed` — for every finite non-empty alphabet $X$ and every non-integer $\alpha>1$:
  a non-empty pattern set characterises the words containing an $\alpha$-power **iff**
  `Allowed (card X) α`, where
  `Allowed s α := s = 1 ∨ (s = 2 ∧ α < 2) ∨ (3 ≤ s ∧ α ≤ 1 + 1/s)`.
- `Circular.fixed_finite` — the same with an explicit finite list of non-empty patterns.
- `Circular.fixed_no` — for arbitrary variable alphabets $D$ and arbitrary pattern sets
  $P\subseteq D^*$ (including infinite sets), no characterisation exists when `Allowed` fails.
- `Circular.universal` — no single pattern set works over all finite alphabets, for any non-integer
  $\alpha>1$.
- `Circular.infinite_no`, `Circular.empty_yes` — the infinite and empty alphabet cases.
- `Shallit.liftGap`, `Shallit.witnesses`, `Shallit.ternary` — the gap-lifting construction;
  `Circular.binary`, `Circular.liftGood`, `Circular.dense` — the binary construction;
  `Shallit.classification`, `Shallit.above`, `Shallit.no_patterns` — the $s\ge3$, $1<\alpha<2$
  classification.

## Note on integrity

`SHA256SUMS.txt` hashes all files of the original release package (18 entries). The git
repository adds documentation files and moves the log files into `logs/`; the `.lean` sources, the
scripts, `environment.txt` and `SHA256SUMS.txt` itself are byte-identical to the checked release, so
their recorded hashes remain valid. Two entries are not stored in git: `complete.ndjson` (the 50.6
MB archived kernel export, distributed as a release asset, hash `9D692116…6106BA`) and
`完整证明.md` (the release copy of the Chinese proof; the repository carries an annotated copy at
`paper/shallit-38-zh.md`, whose proof content is unchanged but whose front matter and internal links
were adapted to the repository layout, so its hash differs).
