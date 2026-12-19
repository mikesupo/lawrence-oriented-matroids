# The two largest counts of 2-neighborly reorientations in Lawrence oriented matroids

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory (S.A.I.L.)  
Preprint v1.0 · December 18, 2026 · No peer review or priority claimed

[Zenodo · DOI 10.5281/zenodo.25404374](https://doi.org/10.5281/zenodo.25404374) · [Read the paper](SAIL_Roudneff_First_and_Second_v1_0.pdf) · [Download the proof archive](https://github.com/mikesupo/lawrence-oriented-matroids/raw/main/SAIL_Roudneff_Proofs_v1_0.zip) · [Try the interactive board](https://suposystem.ai/research/lawrence-oriented-matroids/#one-cell)

In rank 9 on 14 labels, a board with constant columns has 2,214 qualifying reorientations. Changing either of two particular cells brings the count down to 2,184. No board has a score in between. The interactive example lets you try all 32 single-cell changes.

For ranks 6 through 17 and any n ≥ r+1, the maximum count equals the alternating count, and the maximizing boards are exactly those with constant active columns. For n ≥ r+3, the gap to the next distinct count is 4 in rank 6 and (r−3)(r−4) in ranks 7 through 17. Exactly 2^(n−2) ordered boards realize that second score. Each level gives one class up to relabeling and reorientation. The result concerns Lawrence oriented matroids. Complementary choices count separately.

## Check the proofs

Extract the ZIP into its own directory. It contains the Lean sources, a plain-text copy of the paper, independent programs, finite tables and build logs. On Linux x86-64 with Lean 4.19.0, leanc and Python 3.10 or later, run the following commands from the repository root.

```sh
unzip SAIL_Roudneff_Proofs_v1_0.zip -d proof-check
cd proof-check
sha256sum -c SHA256SUMS
python3 verify.py --foundation --negative
python3 verify.py --negative --jobs 2
python3 verify.py --kernel --negative
```

The full proof uses compiled finite decisions and depends on Lean.ofReduceBool. The kernel-only route covers ranks 6 through 8. Both handle all label counts in scope. Start with lean/MatroidResult.lean for the combined theorem, abstract_extrema. The archive README explains the proof structure and gives further tests.

## How to cite

Moniz, M. S. (2026). *The two largest counts of 2-neighborly reorientations in Lawrence oriented matroids* (Version 1.0) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.25404374

## Earlier work and credits

Page 12 discusses earlier bounds, reductions, the board model and finite equality counts from [Hernández-Ortiz, Knauer and Montejano](https://arxiv.org/abs/2306.00414v2) and [Hernández-Ortiz and Montejano](https://arxiv.org/abs/2509.20255v2). See also their [computational materials](https://github.com/Rangel-h/Lawrence-k-neighborly/tree/f0f69b0e714d1ae5bd20400a3ae633e681163cc1) and the [alternating-count companion](https://doi.org/10.5281/zenodo.25316193).

Michael S. Moniz directed the research. Claude and ChatGPT (Astra) assisted with mathematical derivations, programming, drafting and verification. Page 13 describes their contributions.

[Paper and documentation · CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/) · [Software · Apache 2.0](LICENSE) · [NOTICE](NOTICE) · [Citation](CITATION.cff)
