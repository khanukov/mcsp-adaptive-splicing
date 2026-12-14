# Adaptive splicing and one-work-tape time lower bounds for MCSP

Dmitry Khanukov · Preprint · v1.0.0 · 14 December 2026

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Finite theorem](Uniform.lean) · [Asymptotic theorems](Consequences.lean) · [Seed distribution](Distribution.lean) · [Verification log](REPLAY.txt) · [Prior work](REVIEW.md)

## Citation and reuse

**Preprint.** Dmitry Khanukov (2026). [*Adaptive splicing and one-work-tape time lower bounds for MCSP*](https://github.com/khanukov/mcsp-adaptive-splicing/blob/v1.0.0/paper.pdf). Version 1.0.0.

**Lean formalization.** Khanukov, D. (2026). *Adaptive splicing and one-work-tape time lower bounds for MCSP — Lean 4 formalization* (Version 1.0.0) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25207573](https://doi.org/10.5281/zenodo.25207573)

[BibTeX for both works](CITATION.bib) · [CITATION.cff](CITATION.cff) · [All versions](https://doi.org/10.5281/zenodo.25207572) · [Archived Git revision](https://archive.softwareheritage.org/swh:1:rev:cf9c1ea1e424be9c3869261522ba82aa4d72db82)

Please cite the preprint in research building on this result. The text and documentation are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The formalization, scripts and verification files use the [MIT License](LICENSES/MIT.txt). See [LICENSE](LICENSE) for scope.

## Verified theorem

Let N = 2ⁿ. A nondeterministic machine reads the truth table in increasing binary order on a separate one-way read-only input, with one initially blank two-way binary work tape. It accepts exactly the tables of circuit size at most S at this length. Circuits have binary AND and OR, unary NOT, free inputs and constants, and unrestricted fan-out. The threshold is fixed for the length.

For n ≥ 8, at most N states and 2²¹ n³ ≤ S ≤ N/(64n), there is an accepted table on which **every accepting path** of length t satisfies

    N S ⌊log₂ S⌋ < 2²⁸ n² t.

The [finite bound](Uniform.lean) and the two [eventual bounds](Consequences.lean) require no external rank theorem, circuit-size hypothesis for a generator, or unproved machine lemma. The correctness premise specifies the decision problem. For each fixed machine the eventual bounds apply at every sufficiently large length where the machine is correct.

| Threshold | Binary order | Any address bijection |
|---|---|---|
| S = ⌊2^(μn)⌋, fixed real 0 < μ < 1 | Ω_μ(NS/n) | Ω(NS/n³) |
| S = n⁷ | Ω(Nn⁵ log n) | Ω(Nn⁴) |

The last column retains the [earlier result](Asymptotic.lean). No bounded-error, oracle, unrestricted machine, or P versus NP separation is claimed.

## A source chosen before the machine

[Adaptive.universalSource](Distribution.lean) chooses one map from a finite uniform seed space into YES for each admissible pair (n,S). For **each** machine of at most N states that accepts only YES words, at most 1/N of the seeds admit a path accepting within the displayed threshold, including equality. The set of exceptions may differ by machine. Seed multiplicities count. This does not assert uniform sampling from all YES tables.

Why the order matters is visible in [Grid.lean](Grid.lean). Divide the input into rows of P bits, where P is the largest power of two at most n. A color consuming J in a path and having u boundary events meets at most |J|/P + u + 1 rows. A local record needs a probability bound only when it costs fewer than |J| bits. Such a record meets few enough rows to use polynomial interpolation. The circuit emits P bits per evaluation and shares subset sums across coefficient blocks.

## Reproduce

Use Linux, Bash, Git, elan with the pinned Lean 4.19.0 toolchain, Python 3.11+ and sha256sum. From the repository root run

    bash cache.sh
    bash verify.sh

The first command obtains the relevant mathlib cache. The mathlib revision is c44e0c8ee63ca166450922a373c7409c5d26b00b. First use requires network access for dependencies. The second command builds the project, checks 24 dependency reports, verifies the manifest and runs six regression scripts. The permitted foundations are propext, Classical.choice and Quot.sound. A clean project build used cached external dependencies. To rebuild the paper use Tectonic 0.17.0 on paper.tex. With the resources cached, run tectonic --only-cached paper.tex. Rebuilding the PDF may change its bytes, so verify the original files first.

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

## Versions and limits

[Version 0.2.0](https://github.com/khanukov/mcsp-adaptive-splicing/tree/201acedf3e08d93886e1c2b9c8bdd6131a213bef) proves the arbitrary-order bounds. [Version 0.3.0](https://github.com/khanukov/mcsp-adaptive-splicing/tree/b56e295ffa8714a095c287bbd2fe43d6a3eb2426) adds the binary-order proof and the source chosen before the machine. The alternative bilinear-rank construction, optimality of full k-wise independence and further barriers in [the historical proposal](https://github.com/khanukov/mcsp-adaptive-splicing/blob/b56e295ffa8714a095c287bbd2fe43d6a3eb2426/PAPER.md) and [research notes](https://github.com/khanukov/mcsp-adaptive-splicing/blob/b56e295ffa8714a095c287bbd2fe43d6a3eb2426/Derivations.md) are outside this certificate. The old [preliminary lemmas](Splice.lean) are built separately from the main proof.

Version 1.0.0 retains the Lean sources of version 0.3.0. It updates the paper, licenses, citation and [deposit information](DEPOSIT.md). The proof archive excludes the two historical notes linked above. SHA256SUMS covers the archive contents except itself and the generated REPLAY.txt.

## Research context and AI use

Dmitry Khanukov obtained this result while investigating an approach to P versus NP and presents it as a separate contribution. He used OpenAI GPT-6.3 Astra in proof development. The model proposed the aligned-row argument and assisted with formalization in Lean 4, regression tests and the manuscript. Dmitry Khanukov is the sole author and takes responsibility for the work. This preprint has not been peer reviewed.
