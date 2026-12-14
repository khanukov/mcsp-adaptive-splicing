# Adaptive splicing and one-work-tape time lower bounds for MCSP

Dmitry Khanukov · Preprint v1.0.2 · 14 December 2026

**This preprint has not been peer reviewed.**

The Minimum Circuit Size Problem (MCSP) asks whether a given truth table can be computed by a Boolean circuit of size at most S. We prove a lower bound on the time needed to recognize such tables on a nondeterministic machine with a separate one-way input and one binary work tape. The proof combines parts of different accepting computations and exploits the order in which the input is read.

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Finite theorem](Uniform.lean) · [Asymptotic theorems](Consequences.lean) · [Seed distribution](Distribution.lean) · [Verification log](REPLAY.txt) · [Prior work](REVIEW.md)

## Verified theorem

Let N = 2ⁿ. A nondeterministic machine reads the truth table in increasing binary order on a separate one-way read-only input, with one initially blank two-way binary work tape. It accepts exactly the tables of circuit size at most S at this length. Circuits have binary AND and OR, unary NOT, free inputs and constants, and unrestricted fan-out. The threshold is fixed for the length.

For n ≥ 8, at most N states and 2²¹ n³ ≤ S ≤ N/(64n), there is an accepted table on which **every accepting path** of length t satisfies

    N S ⌊log₂ S⌋ < 2²⁸ n² t.

The [finite proof](Uniform.lean) includes the construction of the input distribution and the circuit size bound. For each fixed machine, the [asymptotic bounds](Consequences.lean) apply at every sufficiently large length where the machine is correct.

| Threshold | Binary order | Any address bijection |
|---|---|---|
| S = ⌊2^(μn)⌋, fixed real 0 < μ < 1 | Ω_μ(NS/n) | Ω(NS/n³) |
| S = n⁷ | Ω(Nn⁵ log n) | Ω(Nn⁴) |

The [arbitrary-order bounds](Asymptotic.lean) hold for every fixed bijection between input positions and addresses. Both columns concern exact recognition in the machine model above.

**Scope.** These bounds do not cover bounded-error algorithms, oracle machines or unrestricted Turing machines. We make no claim of a separation between P and NP.

**Related work.** For fixed rational μ, [Thistlethwaite](https://github.com/cubicexpression/one-tape-mcsp-lean/blob/d180ebbdd7ab4cb47267519ec069c0de32581879/paper.pdf) gives Ω(NS/n²) in Lean and reports Ω(NS) using a rank bound justified outside Lean. Our Ω(NS/n) proof includes the circuit construction in Lean. The [comparison](REVIEW.md) explains the different models and why the case S = n⁷ needs separate analysis.

## A source chosen before the machine

[Adaptive.universalSource](Distribution.lean) chooses one map from a finite uniform seed space into YES for each admissible pair (n,S). For **each** machine of at most N states that accepts only YES words, at most 1/N of the seeds admit a path accepting within the displayed threshold, including equality. The set of exceptions may differ by machine. Seed multiplicities count. This does not assert uniform sampling from all YES tables.

The gain from binary order comes from [counting the rows read by a computation](Grid.lean). Partition the input into consecutive rows of P bits, where P is the largest power of two at most n. A part of the computation that consumes positions J and has u boundary events meets at most |J|/P + u + 1 rows. Only records shorter than |J| bits need a probability bound. These records meet few enough rows for polynomial interpolation to give the required uniformity. The circuit emits P bits per evaluation and shares subset sums across coefficient blocks.

## Reproduce

[GitHub Actions](https://github.com/khanukov/mcsp-adaptive-splicing/actions/workflows/verify.yml) runs the commands below on pushes to `main`, version tags and pull requests. The [workflow](.github/workflows/verify.yml) also supports manual runs.

Use Linux, Bash, Git, elan with the pinned Lean 4.19.0 toolchain, Python 3.11+ and sha256sum. From the repository root run

    bash cache.sh
    bash verify.sh

The first command obtains the relevant mathlib cache. The mathlib revision is c44e0c8ee63ca166450922a373c7409c5d26b00b. First use requires network access for dependencies. The second command builds the project, checks 24 dependency reports, verifies the manifest and runs six regression scripts. The permitted foundations are propext, Classical.choice and Quot.sound. The [build log](REPLAY.txt) records the clean build of the v1.0.0 formalization. The Lean sources, dependency lock and verification scripts are unchanged.

To rebuild the preprint, run `xelatex paper.tex` twice with TeX Live. Verify the original files before rebuilding, since the generated PDF may differ at the byte level.

## Proof map

| Component | Lean entry points |
|---|---|
| Machine, acceptance, splicing | [Machine](Machine.lean), [Finite](Finite.lean) |
| Event encoding and local cost | [Partition](Partition.lean), [Encoding](Encoding.lean) |
| Counting and restricted marginals | [Counting](Counting.lean), [Grid](Grid.lean), [RowTail](RowTail.lean) |
| Boolean gates, circuit count and arithmetic | [Circuit](Circuit.lean), [Arithmetic](Arithmetic.lean), [Transfer](Transfer.lean) |
| Field and arbitrary-order baseline | [Source](Source.lean), [Main](Main.lean), [Asymptotic](Asymptotic.lean) |
| Binary addressing and row interpolation | [WordSource](WordSource.lean) |
| Packed Horner evaluation and lane selection | [Packed](Packed.lean), [Selector](Selector.lean) |
| Constants, source tail and finite time | [Strong](Strong.lean), [Uniform](Uniform.lean), [Distribution](Distribution.lean) |
| Fixed-machine asymptotics and dependency reports | [Consequences](Consequences.lean), [Audit](Audit.lean) |

## Citation and reuse

**Preprint.** Dmitry Khanukov (2026). [*Adaptive splicing and one-work-tape time lower bounds for MCSP*](paper.pdf). Version 1.0.2.

**Lean formalization.** Khanukov, D. (2026). *Adaptive splicing and one-work-tape time lower bounds for MCSP — Lean 4 formalization* (Version 1.0.1) [Computer software]. Zenodo. [10.5281/zenodo.25208675](https://doi.org/10.5281/zenodo.25208675)

[BibTeX](CITATION.bib) · [CITATION.cff](CITATION.cff) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.25207572) · [Archive information](DEPOSIT.md)

The DOI identifies the archived software and its accompanying v1.0.1 manuscript. Cite the [revised preprint](paper.pdf) for the mathematical result and the archived software for the Lean proof. The text and documentation are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The formalization, scripts and verification files use the [MIT License](LICENSES/MIT.txt).

## Acknowledgments

OpenAI GPT-6.3 Astra proposed the aligned-row argument and assisted with the Lean 4 formalization, test design and manuscript preparation. The author takes responsibility for the work.
