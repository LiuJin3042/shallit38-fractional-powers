# -*- coding: utf-8 -*-
"""Generate the illustrations for the friendly guide (`guide/`).

Dependencies: matplotlib only. Labels are in English so the figures render identically
everywhere; the captions and explanations are in the guide text.
"""
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

OUT = Path(__file__).resolve().parent
OUT.mkdir(parents=True, exist_ok=True)

GREEN = '#2ea44f'
RED = '#d1242f'
BLUE = '#0969da'
ORANGE = '#fb8500'
GREY = '#6e7781'
INK = '#1f2328'

plt.rcParams.update({
    'font.size': 11,
    'text.color': INK,
    'axes.edgecolor': '#d0d7de',
    'axes.labelcolor': INK,
    'xtick.color': GREY,
    'ytick.color': GREY,
    'figure.dpi': 150,
})


def box(ax, x, y, w, h, text, face, size=14):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.02,rounding_size=0.06',
                                linewidth=1.4, facecolor=face, edgecolor=face))
    ax.text(x + w / 2, y + h / 2, text, ha='center', va='center',
            fontsize=size, fontweight='bold', color='white')


def chars(ax, x0, y, gap, word, size=20, color=INK):
    """Draw the characters of `word` at fixed positions; return their centres."""
    xs = []
    for i, ch in enumerate(word):
        x = x0 + i * gap
        ax.text(x, y, ch, ha='center', va='center', fontsize=size,
                family='monospace', color=color)
        xs.append(x)
    return xs


# ---------------------------------------------------------------- patterns.png
def fig_patterns():
    fig, ax = plt.subplots(figsize=(8.6, 4.2))
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 6)
    ax.axis('off')
    ax.text(0.1, 5.72, 'Templates (patterns): placeholders that must be filled by non-empty words',
            fontsize=11.5, fontweight='bold', color=INK)
    ax.text(0.1, 4.55, 'XX', fontsize=15, fontweight='bold', color=INK, ha='left')
    ax.text(0.1, 4.18, '= the same block twice', fontsize=10, color=GREY)
    box(ax, 2.1, 4.35, 0.9, 0.62, 'X', '#afb8c1')
    box(ax, 3.1, 4.35, 0.9, 0.62, 'X', '#afb8c1')
    ax.text(4.25, 4.66, 'fill X with  ab   →   ab ab', fontsize=10.5, color=INK)
    ax.text(4.25, 4.30, 'this word contains a square', fontsize=10, color=GREY)
    ax.text(0.1, 2.85, 'XYX', fontsize=15, fontweight='bold', color=INK, ha='left')
    ax.text(0.1, 2.48, '= a block, something, the same block', fontsize=10, color=GREY)
    box(ax, 2.1, 2.65, 0.9, 0.62, 'X', '#afb8c1')
    box(ax, 3.1, 2.65, 0.9, 0.62, 'Y', '#d0d7de')
    box(ax, 4.1, 2.65, 0.9, 0.62, 'X', '#afb8c1')
    ax.text(5.25, 2.96, 'fill X = a, Y = b   →   a b a', fontsize=10.5, color=INK)
    ax.text(5.25, 2.60, 'the first and last letters agree', fontsize=10, color=GREY)
    ax.text(0.1, 1.15, "Shallit's classic example:", fontsize=10.5, fontweight='bold', color=INK)
    ax.text(0.1, 0.72, 'a word contains an overlap  a x a x a   ⇔   some factor matches XXX or XYXYX',
            fontsize=10.2, color=INK)
    plt.tight_layout()
    plt.savefig(OUT / 'patterns.png', bbox_inches='tight', facecolor='white')
    plt.close(fig)


# ---------------------------------------------------------------- the-trick.png
def fig_trick():
    fig, ax = plt.subplots(figsize=(8.6, 4.6))
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 7)
    ax.axis('off')
    ax.text(0.1, 6.72, 'The counterexample trick: replace letters by blocks to destroy a repetition',
            fontsize=11.5, fontweight='bold', color=INK)

    ax.text(0.1, 5.5, 'before', fontsize=10.5, color=GREY, style='italic')
    xb = chars(ax, 3.0, 5.5, 0.8, '020')
    ax.annotate('', xy=(xb[2], 5.05), xytext=(xb[0], 5.05),
                arrowprops=dict(arrowstyle='<->', color=BLUE, lw=1.4))
    ax.text(4.05, 4.92, 'same letter, distance 2', fontsize=10, color=BLUE, ha='left')
    ax.text(2.55, 4.55, 'the block  02  repeats 1.5 times:  exponent = 3/2',
            fontsize=10.5, color=INK)

    ax.annotate('', xy=(3.6, 4.15), xytext=(3.6, 4.75),
                arrowprops=dict(arrowstyle='->', color=ORANGE, lw=2))
    ax.text(3.9, 4.42, 'replace  0→0,  1→1,  2→12', fontsize=10.5, color=ORANGE,
            fontweight='bold')

    ax.text(0.1, 3.2, 'after', fontsize=10.5, color=GREY, style='italic')
    xa = chars(ax, 3.0, 3.2, 0.8, '0120')
    ax.annotate('', xy=(xa[3], 2.75), xytext=(xa[0], 2.75),
                arrowprops=dict(arrowstyle='<->', color=BLUE, lw=1.4))
    ax.text(3.35, 2.62, 'same letter, distance 3', fontsize=10, color=BLUE, ha='left')
    ax.text(2.55, 2.25, 'the best repetition now has exponent 4/3', fontsize=10.5, color=INK)

    ax.add_patch(Rectangle((0.1, 0.95), 9.6, 1.05, facecolor='#f6f8fa',
                           edgecolor='#d0d7de', linewidth=1))
    ax.text(0.35, 1.63, 'For every  α  with  4/3 < α ≤ 3/2 :', fontsize=11, color=INK)
    ax.text(0.35, 1.22, 'the left word has an α-power, the right word does not  ⇒  no template set can work.',
            fontsize=10.5, color=RED, fontweight='bold')
    plt.tight_layout()
    plt.savefig(OUT / 'the-trick.png', bbox_inches='tight', facecolor='white')
    plt.close(fig)


# ---------------------------------------------------------------- thresholds.png
def fig_thresholds():
    fig, ax = plt.subplots(figsize=(8.8, 5.0))
    smax = 12
    alphas = [1 + i / 200 for i in range(0, 381)]
    grid = []
    for a in alphas:
        grid.append([1 if ((s == 1) or (s == 2 and a < 2) or (s >= 3 and a <= 1 + 1 / s)) else 0
                     for s in range(1, smax + 1)])
    ax.imshow(grid, origin='lower', aspect='auto',
              cmap=matplotlib.colors.ListedColormap(['#ffd7d5', '#d7f5dd']),
              extent=[0.5, smax + 0.5, 1.0, 2.9], interpolation='nearest')
    ss = list(range(3, smax + 1))
    ax.plot(ss, [1 + 1 / s for s in ss], color=GREEN, lw=2.4,
            label=r'boundary  $\alpha = 1 + 1/s$')
    ax.axhline(2, color=GREY, lw=1, ls=':')
    ax.text(0.65, 2.04, r'$\alpha = 2$ is an integer: excluded by the problem (trivially yes)',
            fontsize=8.8, color=GREY)
    ax.set_xlabel('alphabet size  s')
    ax.set_ylabel(r'exponent  $\alpha$')
    ax.set_xlim(0.5, smax + 0.5)
    ax.set_ylim(1.0, 2.9)
    ax.set_xticks(range(1, smax + 1))
    ax.set_title('Does a fixed set of patterns characterise the α-powers?  (non-integer α > 1)',
                 fontsize=11.5, color=INK, pad=28)
    ax.text(0.6, 1.06, 'green = YES,  red = NO', fontsize=9.5, color=INK, fontweight='bold')

    style = dict(fontsize=9.4, color=INK, ha='left',
                 arrowprops=dict(arrowstyle='->', color=INK, lw=1))
    ax.annotate('1 letter:\nalways YES', xy=(1, 2.5), xytext=(6.7, 2.62), **style)
    ax.annotate('2 letters:\nYES iff 1<α<2', xy=(2, 1.75), xytext=(6.7, 2.18), **style)
    ax.annotate('s ≥ 3 letters:\nYES iff α ≤ 1+1/s', xy=(8, 1 + 1 / 8), xytext=(6.7, 1.52), **style)
    ax.plot([3], [4 / 3], marker='o', ms=4, color=INK)
    ax.text(3.25, 1.34, 's = 3:  4/3', fontsize=9, color=INK)
    ax.legend(loc='upper left', bbox_to_anchor=(0.63, 1.0), frameon=False, fontsize=9.5)
    plt.tight_layout()
    plt.savefig(OUT / 'thresholds.png', bbox_inches='tight', facecolor='white')
    plt.close(fig)


# ---------------------------------------------------------------- coverage.png
def fig_coverage():
    fig, ax = plt.subplots(figsize=(8.8, 3.8))
    ax.set_xscale('log')
    ax.set_xlim(1e-6, 0.1)
    ax.set_ylim(0, 4.6)
    ax.axis('off')
    ax.set_title('The last open window, measured by the distance  δ = 2 − α  to the exponent 2',
                 fontsize=11.5, color=INK)

    d_new = 2 ** -16
    d_this = 1 / 27
    y0, h = 1.35, 0.62
    ax.add_patch(Rectangle((1e-6, y0), d_new - 1e-6, h, facecolor='#ffe3a3',
                           edgecolor=ORANGE, lw=1.3))
    ax.add_patch(Rectangle((d_new, y0), d_this - d_new, h, facecolor='#d7f5dd',
                           edgecolor=GREEN, lw=1.3))
    ax.add_patch(Rectangle((d_this, y0), 0.1 - d_this, h, facecolor='#ddf4ff',
                           edgecolor=BLUE, lw=1.3))

    ax.annotate('the previously open window (2 − 2⁻¹⁶, 2)\nnow closed by this work',
                xy=(1.2e-6, y0 + h + 0.02), xytext=(1.25e-6, y0 + h + 1.05),
                fontsize=9.2, color=ORANGE, ha='left',
                arrowprops=dict(arrowstyle='->', color=ORANGE, lw=1))
    ax.annotate('overlap of the two proofs',
                xy=(2.5e-4, y0 + h), xytext=(1.1e-4, y0 + h + 0.75),
                fontsize=9.2, color=GREEN, ha='left',
                arrowprops=dict(arrowstyle='->', color=GREEN, lw=1))
    ax.annotate('closed by earlier work\n(α ≤ 2 − 2⁻¹⁶)',
                xy=(3e-2, y0 + h + 0.02), xytext=(1.6e-2, y0 + h + 1.05),
                fontsize=9.2, color=BLUE, ha='left',
                arrowprops=dict(arrowstyle='->', color=BLUE, lw=1))
    ax.annotate('δ = 2⁻¹⁶ ≈ 0.000015', xy=(d_new, y0 - 0.02), xytext=(1.5e-5, y0 - 0.95),
                fontsize=9, color=INK,
                arrowprops=dict(arrowstyle='->', color=INK, lw=1))
    ax.annotate('δ = 1/27 ≈ 0.037', xy=(d_this, y0 - 0.02), xytext=(1.2e-2, y0 - 0.95),
                fontsize=9, color=INK,
                arrowprops=dict(arrowstyle='->', color=INK, lw=1))
    ax.text(1.2e-6, y0 - 0.62, '← closer to 2', fontsize=9, color=GREY)
    ax.text(0.055, y0 - 0.62, 'farther from 2 →', fontsize=9, color=GREY)
    ax.text(1.1e-6, 0.2, 'this work covers every δ < 1/27, i.e. the whole interval (2 − 1/27, 2)',
            fontsize=9.5, color=GREEN, fontweight='bold')
    plt.tight_layout()
    plt.savefig(OUT / 'coverage.png', bbox_inches='tight', facecolor='white')
    plt.close(fig)


fig_patterns()
fig_trick()
fig_thresholds()
fig_coverage()
print('wrote figures to', OUT)
for p in sorted(OUT.glob('*.png')):
    print(' ', p.name, p.stat().st_size, 'bytes')
