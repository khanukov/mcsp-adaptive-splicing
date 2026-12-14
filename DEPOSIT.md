# Deposit draft for author review

**Title** — Adaptive splicing and one-work-tape time lower bounds for MCSP

**Proposed creator** — Dmitry Khanukov. Confirm contributor list and order before deposit.

**Version** — 0.2.0. The repository contains a research preprint and its Lean 4 verification artifact.

**Description**

We prove a time lower bound for exact MCSP on nondeterministic machines with separate one-way input and one two-way binary work tape. For N = 2ⁿ and 2²¹ n³ ≤ S ≤ N/(64n), a machine with at most N states has some YES input on which every accepting path takes more than NS/(2²² n³) steps. For a fixed machine this gives Ω(NS/n³) at S = ⌊2^(μn)⌋ for every fixed 0 < μ < 1, and Ω(Nn⁴) at S = n⁷. Local tape regions are cut according to input consumption. Independent choices of projections can then be spliced inside an accepted set. A finite-field source yields a lower-tail estimate over random seeds. The release includes the formal development, dependency lock, build instructions and finite checks. Historical supplements contain stronger proposals outside the certified results. Substantial AI assistance was used in preparing the proofs, software and manuscript. The preprint awaits independent peer review.

**Keywords** — MCSP, computational complexity, circuit complexity, nondeterminism, limited independence, Lean 4.

**Repository** — https://github.com/khanukov/mcsp-adaptive-splicing

## Deposit checklist

- Confirm the author list, affiliations, contributor roles, applicable AI disclosure and any ORCID identifiers. No affiliation or ORCID has been inferred.
- Choose licensing terms for the paper and for the code separately. Check rights to the older regression scripts and notes. This snapshot does not grant an open license.
- Use paper.pdf for the preprint and the matching source archive for the proof. The manuscript source is paper.tex. If separate software and preprint records are created, link their identifiers and avoid double-depositing a GitHub release.
- Freeze the commit used for publication, verify SHA256SUMS and retain REPLAY.txt. The source archive excludes downloaded dependencies. The locked dependency graph is in lake-manifest.json.
- Before publishing a permanent record, review theorem scope, related work and author metadata. Add a DOI to the citation only after it has been issued.
