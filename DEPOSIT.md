# Proposed Zenodo record for review

| Field | Value |
|---|---|
| Resource type | Publication / Preprint |
| Title | Adaptive splicing and one-work-tape time lower bounds for MCSP |
| Creator | Khanukov, Dmitry |
| Version | 0.3.0 |
| Language | English |
| Date of this public research version | 2026-12-14 |
| Keywords | Minimum Circuit Size Problem, one-work-tape Turing machines, time lower bounds, nondeterminism, limited independence, Lean 4 |
| Repository | https://github.com/khanukov/mcsp-adaptive-splicing |
| Files | paper.pdf and mcsp-adaptive-splicing-0.3.0.zip |
| Status | Research preprint, awaiting peer review |

## Description for the record

We prove a time lower bound for exact MCSP on nondeterministic machines with a separate one-way read-only input and one two-way binary work tape. Let N = 2ⁿ and 2²¹ n³ ≤ S ≤ N/(64n). In increasing binary truth-table order, some YES input requires more than NS⌊log₂ S⌋/(2²⁸ n²) steps on every accepting path, for n ≥ 8 and machines with at most N states. This yields Ω_μ(NS/n) for S = ⌊2^(μn)⌋ and each fixed 0 < μ < 1, and Ω(Nn⁵ log n) for S = n⁷. A single distribution on YES tables gives a fast-seed fraction of at most 1/N for each sound machine. We combine adaptive splicing of computations with a source uniform on selected rows and a Boolean circuit for blocked polynomial evaluation. The accompanying Lean 4 development verifies the source, its circuit size, the machine argument and the final bounds.

The manuscript and software were developed with substantial AI assistance. These results concern the stated restricted machine model. They do not establish a separation of P and NP.

## Record preparation

Use the [Zenodo upload guide](https://help.zenodo.org/docs/deposit/create-new-upload/). This version is prepared for a single preprint record with a supporting proof archive. The accompanying archive includes the manuscript, locked dependencies manifest, sources and build log. It omits external packages and compiled Lean objects. The ZIP comment contains the GitHub commit identifier. For a persistent code reference use the repository URL followed by /tree/ and that identifier.

1. Confirm creator order, affiliations, rights to all included materials, AI disclosure and any verified ORCID. No institutional affiliation or identifier has been inferred.
2. Select terms for the paper and the code, checking any default license in the deposit form. This version makes no new license grant.
3. Verify the archive checksum and run the two commands in README.md on an extracted copy. SHA256SUMS covers the payload except itself and the generated replay log. The external archive hash also covers both of those files.
4. Preview the title, author, formulas, file list, and visibility. Confirm the appropriate publication date. No DOI is claimed. If separate software and preprint records are later desired, link them and check for duplicates before enabling GitHub release archiving.
