# Pattern Characterisations of Fractional Powers

### A complete answer to Shallit's Problem 38, with a Lean 4 formalisation

[![License: CC BY 4.0 (text) / MIT (code)](https://img.shields.io/badge/license-CC--BY--4.0%20(text)%20%2F%20MIT%20(code)-blue)](#license)
[![Lean 4](https://img.shields.io/badge/Lean-4.37.0--rc2-purple)](https://lean-lang.org/)
[![Verification](https://img.shields.io/badge/kernel--checked-leanchecker%20%2B%20Nanoda-2ea44f)](#verification)
[![finite checks](https://github.com/LiuJin3042/shallit38-fractional-powers/actions/workflows/finite-checks.yml/badge.svg)](https://github.com/LiuJin3042/shallit38-fractional-powers/actions/workflows/finite-checks.yml)

> **Status.** Unrefereed preprint / research release (v1.0, December 2026). The main results are
> formalised and kernel-checked in Lean 4; an independent verification of both the mathematics and
> the formalisation is included in [`verification/`](verification/). These results have not yet been
> peer-reviewed.

> **New here? Start with the illustrated, from-scratch guide** — no mathematics background needed:
> **[中文导览](guide/zh.md)** · **[English guide](guide/en.md)**. It builds up from repeated
> letters to the full answer and the new construction, with figures.

---

## The problem

In Oberwolfach Report 37/2010 (*Mini-Workshop: Combinatorics on Words*, p. 2231), Jeffrey Shallit asked:

> **Problem 38.** Let $\alpha>1$ be a real number that is not an integer. Is there any set of
> patterns $P$, finite or infinite, such that $x$ has an occurrence of an $\alpha$-power iff some
> factor of $x$ matches some pattern $p\in P$?

A word *contains an occurrence of an $\alpha$-power* if some factor is an exact $p/q$-power
($y^e y'$, with $e\ge 1$, $y'$ a prefix of $y$, and $|y^e y'|/|y| = p/q \ge \alpha$).
Matching is under a **non-erasing** morphism; patterns are non-empty. The original statement does not
say whether a single pattern set must serve all finite alphabets or may depend on a fixed alphabet;
we answer **both readings**.

## The answer

Throughout, $\alpha>1$ is a non-integer real and $s$ is the size of a fixed alphabet.

| Setting | Does a pattern set exist? |
|---|---|
| One pattern set that works for **all** finite alphabets | **No**, for every non-integer $\alpha>1$ |
| Fixed alphabet, $s=1$ | **Yes**, for every non-integer $\alpha>1$ (pattern $X^{\lceil \alpha\rceil}$) |
| Fixed alphabet, $s=2$ | **Yes iff $1<\alpha<2$**: $\{XX,XYX\}$ for $\alpha\le 3/2$, and $\{XX\}$ for $3/2<\alpha<2$ |
| Fixed alphabet, $s\ge 3$ | **Yes iff $\alpha\le 1+\frac1s$** (then the two patterns $\{XX,XYX\}$ suffice); equality included |
| Infinite alphabet | **No**, for every non-integer $\alpha>1$ |
| Empty alphabet | **Yes** (the empty set of patterns) |

In particular: **at most two non-empty patterns are ever needed**, and where a pattern set is
impossible, even allowing infinitely many patterns (and arbitrary variable alphabets) does not help.

## What is new here

The fixed-alphabet classification for $s\ge 3$ was obtained in the unrefereed 2026 preprint of
A. Ferudun *except* for the explicit open window $2-2^{-16}<\alpha<2$, which that preprint leaves
open. This work:

1. **Fills the last open window.** A new infinite construction (Leech's 13-uniform substitution $L$,
   together with a non-uniform substitution $F$ whose third image has length 31, and a "gap-lifting"
   lemma $G_{11}(U)\Rightarrow G_{11}(L(U))$ and $G_{11}(U)\Rightarrow G_{27}(F(U))$) covers **all**
   of $2-\frac1{27}<\alpha<2$ — in particular the whole window $(2-2^{-16},2)$ — thereby completing
   the fixed-alphabet classification.
2. **Gives a complete, self-contained proof of every case** from the definitions, including the
   elementary small-exponent cases, the binary counterexamples for non-integer $\alpha>2$ and the
   cross-alphabet (universal) reading.
3. **Formalises everything in Lean 4 / Mathlib**, including a formal proof that the
   formal definition is equivalent to the original $y^ey'$ definition; the development is checked by
   the Lean kernel and, independently, by the second kernel implementation Nanoda.
4. **Is independently verified**: five independent verifiers re-derived the mathematics and the
   finite data from scratch (~1,037,000 exact-arithmetic assertions with zero failures), and audited
   the formalisation, the toolchain hashes, the archived kernel export and the negative controls.
   See [`verification/`](verification/).

The new contribution is the window proof, the complete assembly and the formalisation. The universal
reading was previously answered (negatively) in Ferudun's unrefereed preprint — itself possibly
folklore, as Shallit's remark credits Currie and Cassaigne with restricted-range ideas — and is
re-proved here. We therefore do **not** claim the first solution of the whole problem; see
[`paper/shallit-38.md`](paper/shallit-38.md) §8 for a careful discussion of priority.

## The paper

| File | Description |
|---|---|
| [`paper/shallit-38.md`](paper/shallit-38.md) | **Human-readable English paper** (primary reference): introduction, complete proofs, verification chapter, relation to prior work |
| [`paper/shallit-38-zh.md`](paper/shallit-38-zh.md) | Chinese version of the proof |
| [`paper/OWR-problem-38-excerpt.md`](paper/OWR-problem-38-excerpt.md) | Verbatim excerpt of Shallit's Problem 38 from the Oberwolfach report |
| [`guide/`](guide/README.md) | **Illustrated, from-scratch introductions (Chinese and English)** for readers without a mathematics background |

The English paper is a self-contained exposition aimed at mathematicians; it includes the full
construction and all finite certificates, and does not require the Lean development to be read.

## Repository layout

```
paper/            Human-readable paper (English + Chinese) and the verbatim problem excerpt
guide/            Illustrated, from-scratch introductions (Chinese + English), with figures
formalization/    Lean 4 development and reproducible checking scripts
  Complete.lean     Full formalisation: original definition, classification, counterexamples
  Shallit.lean      Earlier (partial) development: the s>=3, 1<alpha<2 classification
  verify.ps1        One-command verification (source check + axiom audit + kernel replay)
  check_finite.py   Independent finite check: gap certificates, seed table, obstruction table
  check_binary.py   Independent finite check: binary substitution local certificates
  table_check.py    Re-derives every numerical table printed in the paper
  logs/             Recorded outputs of the release verification run
verification/     Independent verification of this release
  VERIFICATION.md   Summary of what was checked and the verdict
  reports/          Full reports of the five independent verifiers
  logs/             Fresh re-runs of the verification scripts for this release
archive/v1-partial/  Superseded earlier partial version (s>=3, 1<alpha<2) and its record
```

## Verification

**Quick check (no external download needed).** From the repository root, in PowerShell:

```powershell
powershell -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanOnly -LeanRoot C:\path\to\math\lean
```

This elaborates `Complete.lean` with `-DwarningAsError=true`, scans for forbidden proof
constructs, and checks the 16 axiom-dependency reports (all must be exactly
`[propext, Classical.choice, Quot.sound]`). Expected final line:
`Verified source and all 16 axiom reports.`

**Full check (kernel replay by two independent checkers).** Download the archived proof export
`complete.ndjson` (50.6 MB) from the
[latest release](https://github.com/LiuJin3042/shallit38-fractional-powers/releases/latest) into
`formalization/`, then run

```powershell
powershell -ExecutionPolicy Bypass -File .\formalization\verify.ps1 -LeanRoot C:\path\to\math\lean
```

Expected (abridged) output: `Export SHA256 9D692116…6106BA`, `Lean default kernel accepts the
solution`, `Checked 10002 declarations with no errors`, `Both proof checkers accepted the export.`
(Requires the Lean toolchain and Mathlib described in `formalization/environment.txt`; `verify.ps1`
locates them via `-LeanRoot`.)

**Fresh re-export.** With PowerShell ≥ 7.4 and the same toolchain,
`verify.ps1 -Fresh` re-exports the proof from `Complete.lean` and replays it; the exported file is
byte-identical to the archived one.

**Independent mathematical checks.** The three Python scripts
(`check_finite.py`, `check_binary.py`, `table_check.py`) reproduce every finite certificate in the
paper and need only the Python standard library.

**What was verified, independently of the authors.** The five verification reports in
[`verification/reports/`](verification/reports/) record: a complete line-by-line re-derivation of
every section; exhaustive/randomised checks of the definitions; complete enumeration of all 612
gap words of length 2–18; brute-force evaluation of the constructed counterexample for many values
of $\alpha$ in $(2-1/27,2)$; ~1,037,000 exact-arithmetic assertions about the binary construction;
an audit of the Lean statements against the paper; a hash-level audit of the toolchain and the
archived kernel export; a byte-identical re-export; four kernel-reduction corruption controls; and a
literature search. No fatal error or gap was found; the list of minor wording improvements is in
[`verification/VERIFICATION.md`](verification/VERIFICATION.md).

## Citation

If you use this work, please cite the paper (a `CITATION.cff` is included):

```bibtex
@misc{shallit38_2026,
  title  = {Pattern Characterisations of Fractional Powers: A Complete Answer to Shallit's Problem 38},
  year   = {2026},
  note   = {With a Lean 4 formalisation. Unrefereed research release.},
  url    = {https://github.com/LiuJin3042/shallit38-fractional-powers}
}
```

## License

- **Text, paper and documentation:** [CC BY 4.0](LICENSE-CC-BY-4.0)
- **Lean and Python code:** [MIT](LICENSE)

## Acknowledgements

The finite certificates bridging $(4/3,63/32]$ and the binary counterexample construction are
adapted from A. Ferudun's unrefereed 2026 preprint, whose open window this work closes; the
13-uniform substitution is Leech's classical square-free morphism. We thank the independent
verifiers whose reports are included in this repository.

---

## 中文摘要

**问题**（Shallit，Oberwolfach Report 37/2010，问题 38）：设 $\alpha>1$ 为非整数实数。是否存在
一组模式 $P$（有限或无限），使得词 $x$ 含有 $\alpha$ 次幂当且仅当 $x$ 的某个因子匹配 $P$ 中的某个模式？
匹配允许任意非擦除态射；原题未明确字母表是固定的还是须跨字母表统一。

**入门导览**：不需要数学背景、由浅入深——[中文](guide/zh.md) · [English](guide/en.md)。

**完整答案**：

- 若要求同一组模式对所有有限字母表都成立：**不存在**（对每个非整数 $\alpha>1$）。
- 固定字母表（$s$ 个字母）：$s=1$ 时**恒存在**（$X^{\lceil\alpha\rceil}$）；$s=2$ 时**存在当且仅当 $1<\alpha<2$**
  （$\alpha\le 3/2$ 用 $\{XX,XYX\}$，$3/2<\alpha<2$ 用 $\{XX\}$）；$s\ge3$ 时**存在当且仅当**
  $\alpha\le 1+1/s$（两个模式 $\{XX,XYX\}$ 足够，等号成立）。
- 无限字母表：不存在；空字母表：存在（空模式集）。
- 凡可行之处至多 2 个非空模式；凡不可行之处，即使允许无限多个模式也无济于事。

**本工作的新贡献**：Ferudun 2026 未评审预印本已把固定字母表分类做到只剩窗口
$2-2^{-16}<\alpha<2$ 未解决；本文用 Leech13 等长替换 $L$ 与第三像长 31 的非等长替换 $F$
构造的无限族（配合缺口提升引理 $G_{11}(U)\Rightarrow G_{11}(L(U))$、$G_{11}(U)\Rightarrow G_{27}(F(U))$）
覆盖了整个 $(2-1/27,2)$，从而**补上最后一个窗口、完成分类**；并把全部结论在 Lean 4 / Mathlib 中
从定义出发形式化验证，另经 5 名独立复核人重算（约 103.7 万条精确算术断言，0 失败）。

**诚实定位**：跨字母表读法的否定答案与窗口之外的分类主要来自 Ferudun 的未评审预印本（其中一部分
属初等/民间结论）；本文**不声称**首次解决整个问题，而是「补全最后开放窗口 + 完整整理 + 机器验证」。
详见英文论文第 8 节。
