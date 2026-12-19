# The two largest counts of 2-neighborly reorientations in Lawrence oriented matroids

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory (S.A.I.L.)  
**Preprint v1.0 · December 18, 2026 · No peer review claimed**

[Paper (PDF)](https://suposystem.ai/wp-content/uploads/2026/12/SAIL_Roudneff_First_and_Second_v1_0.pdf) · [Plain-text edition with TeX equations](SAIL_Roudneff_First_and_Second_v1_0.txt) · [Main formal statement](lean/MatroidResult.lean) · [Board counts](lean/AllSizes.lean) · [Finite results](computation/expected_raw.csv)

For a Lawrence oriented matroid of rank r on n labels, count all subsets whose reorientation leaves at least three entries of each sign on every circuit. Complementary subsets count separately. Write c for this count on the alternating matroid.

| Question | Result for 6 ≤ r ≤ 17 |
| --- | --- |
| Which boards maximize the count, n ≥ r+1? | Exactly those with constant active columns. There is one empty board at n = r+1 and 2^(n−3) maximizing boards at n ≥ r+2. |
| What is the second distinct score, n ≥ r+3? | c−4 in rank 6 and c−(r−3)(r−4) in ranks 7–17. |
| Which boards attain second place? | Change one cell in a maximizing board. Use (2,3) or (2,n−5) in rank 6, and (0,n−r−1) or (r−2,r−1) otherwise. Indices start at zero. This gives exactly 2^(n−2) boards. |
| What survives arbitrary signed relabeling? | Each score above gives one equivalence class for each fixed rank and size where it occurs. The two types are distinct. |

For example, at (9,14) the scores are 2,214 and 2,184. Exactly 2,048 ordered boards attain the first score and 4,096 the second. [Try all 32 one-cell changes](computation/single_cell_9_14.csv). The theorem classifies every board, including those that differ from the all-zero board in many positions.

## Rebuild

Use Linux x86-64 with Lean 4.19.0, lean and leanc on PATH, and Python 3.10 or newer. Only the Lean distribution and standard libraries are needed. The two source directories are separate self-contained developments. The verifier creates a new temporary directory for each run and checks source hashes, reported axiom dependencies and the required theorem names. The optional negative tests require specified false propositions to fail.

Run from the extracted directory. Start with the first command to examine the foundation independently of the computational search.

```sh
python3 verify.py --foundation --negative
python3 verify.py --negative --jobs 2
python3 verify.py --kernel --negative
python3 audit_small.py
sha256sum -c SHA256SUMS
```

The verifier assumes ordinary Python execution with assertions enabled. Allow several minutes and several GB of RAM. The full route builds a local Lean plugin for the finite computations. No precompiled objects or external result tables are needed. The last command uses GNU coreutils. See [the computational instructions](computation/README.txt) for independent programs, including C++17 checks.

| Route | Modules | Scope and assumptions |
| --- | ---: | --- |
| Foundation | 8 | Signed minors, circuit axioms, uniform rank, agreement of the two scores and an elimination example. No compiled proof decisions. |
| Full | 48 | Ranks 6–17 for every label count in scope. Finite computations use native_decide and depend on Lean.ofReduceBool, hence on the compiler and runtime. |
| Kernel | 60 | Ranks 6–8 for every label count in scope. Finite computations use kernel reduction and exclude Lean.ofReduceBool. |

All routes permit the standard dependencies propext, Classical.choice and Quot.sound. The separate example audit checks 295,168 small sign matrices and a deliberately defective circuit family. It supplies no hypotheses to Lean.

## Where to read

1. [Circuits](lean/Circuits.lean), [Lawrence construction](lean/LawrenceOM.lean), [rank](lean/UniformOM.lean) and [scores](lean/OMScore.lean). The ground interval is 0 through t with n = t+1. A circuit entry is absent, positive or negative. The axioms are C0–C3, including signed weak elimination. See Björner et al., [Oriented Matroids, 2nd ed., §1.1](https://assets.cambridge.org/97805217/77506/excerpt/9780521777506_excerpt.pdf#page=4).
2. [Grid](lean/Grid.lean), [finite sweep](lean/Sweep.lean), [finite results](lean/GridCorollary.lean) and [kernel alternative](kernel/KernelCorollary.lean). The full grid includes the 78 rank-size pairs with r+3 ≤ n ≤ 2r−3 and two additional checks at (6,10) and (7,12). The manuscript explains their roles on page 9.
3. [Induction](lean/Induct.lean), [multiplicity](lean/Multiplicity.lean), [all sizes](lean/AllSizes.lean), [long-range formula](lean/Formula.lean). The range of n has no upper limit. The Lean argument need not follow every intermediate step of the prose proof.
4. [Signed permutations](lean/Classes.lean), [ordered catalog](lean/Labels.lean), [abstract transfer](lean/MatroidResult.lean). The predicate IsLawrence requires a signed permutation to a matrix circuit family. The combined theorem abstract_extrema does not apply to arbitrary oriented matroids.

See [build transcripts](logs/) and [additional programs](computation/). The archive includes the finite score distributions and independent tests as supporting evidence. The completeness and multiplicity statements use the formal catalog of active boards.

## Earlier work and credits

The comparison on page 12 credits [Hernández-Ortiz, Knauer and Montejano](https://arxiv.org/abs/2306.00414v2) and [Hernández-Ortiz and Montejano](https://arxiv.org/abs/2509.20255v2) for prior bounds, reductions, the board model and finite equality counts. See also [their computational materials](https://github.com/Rangel-h/Lawrence-k-neighborly/tree/f0f69b0e714d1ae5bd20400a3ae633e681163cc1) and [the alternating-count companion](https://doi.org/10.5281/zenodo.25316193). No priority claim is made.

Michael S. Moniz directed the research. Claude and ChatGPT (Astra) assisted with mathematical derivations, programming, drafting and verification. Page 13 describes their contributions.

## Citation and licenses

Moniz, M. S. (2026). *The two largest counts of 2-neighborly reorientations in Lawrence oriented matroids* (Version 1.0) [Preprint]. Solo Artificial Intelligence Laboratory.

[Paper and documentation · CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/) · [Software · Apache 2.0](LICENSE) · [NOTICE](NOTICE) · [Software citation](CITATION.cff)
