# Zenodo record

| Field | Value |
|---|---|
| Resource type | Publication / Preprint |
| Title | Adaptive splicing and one-work-tape time lower bounds for MCSP |
| Creator | Khanukov, Dmitry |
| Version | 1.0.0 |
| Language | English |
| Publication date for this version | 2026-12-14 |
| Keywords | Minimum Circuit Size Problem, one-work-tape Turing machines, time lower bounds, nondeterminism, limited independence, Lean 4 |
| Repository | https://github.com/khanukov/mcsp-adaptive-splicing |
| Files | MCSP-Splicing-1.0.0.pdf and MCSP-Splicing-Lean-1.0.0.zip |
| Licenses | CC BY 4.0 for the paper and documentation, MIT for the software |
| Copyright | © 2026 Dmitry Khanukov |
| Access | Public |
| Status | Preprint, no peer review |

## Description

We prove a time lower bound for exact MCSP on nondeterministic machines with a separate one-way read-only input and one two-way binary work tape. Let N = 2ⁿ and 2²¹ n³ ≤ S ≤ N/(64n). In increasing binary truth-table order, some YES input requires more than NS⌊log₂ S⌋/(2²⁸ n²) steps on every accepting path, for n ≥ 8 and machines with at most N states. This yields Ω_μ(NS/n) for S = ⌊2^(μn)⌋ and each fixed 0 < μ < 1, and Ω(Nn⁵ log n) for S = n⁷. A single distribution on YES tables gives a fast-seed fraction of at most 1/N for each sound machine. We combine adaptive splicing of computations with a source uniform on selected rows and a Boolean circuit for blocked polynomial evaluation. The accompanying Lean 4 development verifies the source, its circuit size, the machine argument and the time bounds.

Dmitry Khanukov obtained this result while investigating an approach to P versus NP and presents it separately. The result concerns the stated machine model and does not resolve P versus NP. This preprint has not been peer reviewed.

Dmitry Khanukov used OpenAI GPT-6.3 Astra in proof development. The model proposed the aligned-row argument and assisted with Lean formalization, test design and preparation of the manuscript. Dmitry Khanukov is the sole author and takes responsibility for the work.

The paper and documentation are licensed under CC BY 4.0. The Lean sources, scripts and verification files are licensed under MIT. Please cite Dmitry Khanukov (2026), “Adaptive splicing and one-work-tape time lower bounds for MCSP”, version 1.0.0.

## Archive

The standalone PDF is identical to paper.pdf in the proof archive. The ZIP comment records the source commit. The archive includes the paper source, the complete Lean development, dependency lock, tests, build log, licenses and citation files. It omits compiled objects, third-party packages and historical research notes. See README.md for reproduction.

The intended deposit is one public preprint record with accompanying software. Use the [Zenodo upload guide](https://help.zenodo.org/docs/deposit/create-new-upload/) and declare both [licenses](https://help.zenodo.org/docs/deposit/describe-records/licenses/). See the [guidance on AI use](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors).
