# The maximal determinant of order 70 and the Gram matrices at equality

Online Resource 2. Supplementary verification materials.
Yuta Kawakami, University of Tsukuba

This package contains the new checks for the one-sided Gram theorem and a
short independent check of the attaining examples. It works offline with
the software below. Use a fresh extraction and leave Python assertions on.

## Quick checks

Run from this directory with Python 3.12 or later.

```sh
python3 check_profiles.py
python3 check_witness.py
```

The first script uses only the standard library. It checks both Gram
matrices of the specified examples at orders 22 and 70 and calculates
the absolute determinants by rational elimination. It also checks the
arithmetic inequalities in the profile argument at 50 values of a.
Its candidate pairs at a = 34 are (3,5) and (5,3). No pairs survive
at a = 38 or 46. These tests say nothing about other block forms.

The second script requires python-flint (tested with 0.9.0).
It checks the determinant and the entire characteristic polynomial of
the row half Gram for each of the 16 corners in Section 6. It exits
silently on success. Neither script proves the unrestricted upper bound.

## Lean 4.32.2

```sh
cd lean
lake build
lean GramDeficit.lean
```

Only the Lean standard library is needed. The list s enumerates all
a+2 coordinates. Set E i j to true when R has entry -1 at i,j.
The sum called tot runs over the list. The name d denotes half the
total deficit. A fresh build reports the axiom sets of these theorems.

* GramDeficit.noIntermediate excludes 0 < d < M by counting weighted
  incidences between maximum entries and entries of weight M-d.
* GramDeficit.profile proves the integer vector lemma in Section 2
  directly from the signed eigenvector equation and energy identity.
  M is a positive attained maximum, h is nonnegative. The proof gives
  h² + M² = a, h nonzero, and precisely two zeros among entries in {0,M}.
* GramDeficit.squareGap proves the last square exclusion, taking D = |c|
  and y the nonnegative integer square root of a⁴-c².

The matrix transfer, the Schur complement formula, the passage from a
rational to an integer square root and the rest of the determinant proof
are given in the paper. The formalization is limited to the steps above.

## Archived computations

The [fixed Zenodo release](https://doi.org/10.5281/zenodo.24703446)
includes order70-final-research.zip (SHA-256
9add581273c09b037d628cc9ba88fb370d8313f7c66c8b32b01e3e0574b8ff1b)
and order70-endpoint-inputs-v1.zip. The old check in clean34_ideal.py is
retained there as an independent finite comparison. Online Resource 1
describes the archived proof reader, the raw catalogue comparison and
the separate structure checks. Those archives are not duplicated here.
