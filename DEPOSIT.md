# Software archive for Zenodo

| Field | Value |
|---|---|
| Resource type | Software |
| Version DOI | [10.5281/zenodo.25208675](https://doi.org/10.5281/zenodo.25208675) |
| DOI for all versions | [10.5281/zenodo.25207572](https://doi.org/10.5281/zenodo.25207572) |
| Title | Adaptive splicing and one-work-tape time lower bounds for MCSP — Lean 4 formalization |
| Creator | Khanukov, Dmitry |
| Version | 1.0.1 |
| Language | English |
| Publication date for this version | 2026-12-14 |
| Keywords | Minimum Circuit Size Problem, one-work-tape Turing machines, time lower bounds, nondeterminism, limited independence, Lean 4 |
| Repository | https://github.com/khanukov/mcsp-adaptive-splicing |
| Files | Source archive of GitHub release v1.0.1, including paper.pdf |
| Licenses | CC BY 4.0 for the paper and documentation, MIT for the software |
| Copyright | © 2026 Dmitry Khanukov |
| Access | Public |
| Status | Software with an accompanying preprint, no peer review |

## Description

We prove a time lower bound for the exact Minimum Circuit Size Problem (MCSP) on nondeterministic machines with a separate one-way read-only input and one two-way binary work tape. Let N = 2ⁿ and 2²¹ n³ ≤ S ≤ N/(64n). In increasing binary truth-table order, some YES input requires more than NS⌊log₂ S⌋/(2²⁸ n²) steps on every accepting path, for n ≥ 8 and machines with at most N states. This yields Ω_μ(NS/n) for S = ⌊2^(μn)⌋ and each fixed 0 < μ < 1, and Ω(Nn⁵ log n) for S = n⁷. There is one distribution on YES tables for which each sound machine with at most N states has probability at most 1/N of accepting within the stated time bound. We combine adaptive splicing of computations with a source uniform on selected rows and a Boolean circuit for blocked polynomial evaluation. The accompanying Lean 4 development verifies the source, its circuit size, the machine argument and the time bounds.

The archive includes the research preprint, the Lean 4.19.0 formalization, pinned dependencies, regression tests and a verification log. The audit covers 24 declarations and allows the standard Lean axioms propext, Classical.choice and Quot.sound.

## Reproduction and citation

This [release](https://github.com/khanukov/mcsp-adaptive-splicing/releases/tag/v1.0.1) revises the preprint and documentation. The Lean sources, dependency lock and tests match the [archived v1.0.0 revision](https://archive.softwareheritage.org/swh:1:rev:cf9c1ea1e424be9c3869261522ba82aa4d72db82). [REPLAY.txt](REPLAY.txt) records the original clean build. See [README.md](README.md) for the verification commands and [Audit.lean](Audit.lean) for the declarations checked.

The DOI identifies the v1.0.1 software archive, including its [original preprint](https://github.com/khanukov/mcsp-adaptive-splicing/blob/v1.0.1/paper.pdf). The [revised preprint](paper.pdf) in the main branch is version 1.0.2 and has not been peer reviewed. [BibTeX](CITATION.bib) provides separate entries for the manuscript and [formalization](CITATION.cff). The [license notice](LICENSE) distinguishes software under MIT from the text under CC BY 4.0.

## Acknowledgments

OpenAI GPT-6.3 Astra proposed the aligned-row argument and assisted with the Lean 4 formalization, test design and manuscript preparation. The author takes responsibility for the work.
