# Software archive for Zenodo

| Field | Value |
|---|---|
| Resource type | Software |
| Version DOI | [10.5281/zenodo.25207573](https://doi.org/10.5281/zenodo.25207573) |
| DOI for all versions | [10.5281/zenodo.25207572](https://doi.org/10.5281/zenodo.25207572) |
| Title | Adaptive splicing and one-work-tape time lower bounds for MCSP — Lean 4 formalization |
| Creator | Khanukov, Dmitry |
| Version | 1.0.0 |
| Language | English |
| Publication date for this version | 2026-12-14 |
| Keywords | Minimum Circuit Size Problem, one-work-tape Turing machines, time lower bounds, nondeterminism, limited independence, Lean 4 |
| Repository | https://github.com/khanukov/mcsp-adaptive-splicing |
| Files | Source archive of GitHub release v1.0.0, including paper.pdf |
| Licenses | CC BY 4.0 for the paper and documentation, MIT for the software |
| Copyright | © 2026 Dmitry Khanukov |
| Access | Public |
| Status | Software with an accompanying preprint, no peer review |

## Description

This release contains the Lean 4 formalization, a research preprint, the dependency lock, regression tests and a verification log. The code uses Lean 4.19.0. The audit checks 24 declarations against the standard Lean axioms propext, Classical.choice and Quot.sound.

We prove a time lower bound for exact MCSP on nondeterministic machines with a separate one-way read-only input and one two-way binary work tape. Let N = 2ⁿ and 2²¹ n³ ≤ S ≤ N/(64n). In increasing binary truth-table order, some YES input requires more than NS⌊log₂ S⌋/(2²⁸ n²) steps on every accepting path, for n ≥ 8 and machines with at most N states. This yields Ω_μ(NS/n) for S = ⌊2^(μn)⌋ and each fixed 0 < μ < 1, and Ω(Nn⁵ log n) for S = n⁷. A single distribution on YES tables gives a fast-seed fraction of at most 1/N for each sound machine. We combine adaptive splicing of computations with a source uniform on selected rows and a Boolean circuit for blocked polynomial evaluation. The accompanying Lean 4 development verifies the source, its circuit size, the machine argument and the time bounds.

Dmitry Khanukov obtained this result while investigating an approach to P versus NP and presents it separately. The result concerns the stated machine model and does not resolve P versus NP. This preprint has not been peer reviewed.

Dmitry Khanukov used OpenAI GPT-6.3 Astra in proof development. The model proposed the aligned-row argument and assisted with Lean formalization, test design and preparation of the manuscript. Dmitry Khanukov is the sole author and takes responsibility for the work.

The paper and documentation are licensed under CC BY 4.0. The Lean sources, scripts and verification files are licensed under MIT. Please cite Dmitry Khanukov (2026), “Adaptive splicing and one-work-tape time lower bounds for MCSP”, version 1.0.0.

## Reproduction and citation

[The release](https://github.com/khanukov/mcsp-adaptive-splicing/releases/tag/v1.0.0) targets the code verified in the [original snapshot](https://github.com/khanukov/mcsp-adaptive-splicing/tree/fa10bbf34c913f30929428b67cf56d51e41515db). Only packaging and metadata have changed since that snapshot. The source archive includes [paper.pdf](paper.pdf), [the full proof](Uniform.lean), [the dependency audit](Audit.lean) and [the original clean build log](REPLAY.txt). The current checksums cover the release files except the log and the checksum list itself. See [README.md](README.md) for the verification commands.

This version uses the GitHub release integration for one software record. The [citation file](CITATION.cff) identifies the archived software. [BibTeX](CITATION.bib) provides separate entries for the formalization and its accompanying preprint. The [license notice](LICENSE) distinguishes software under MIT from the text under CC BY 4.0.
