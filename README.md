# Interval searches for one class of the paper (O6-planes with D4-branes)

Test runs of two C++ programs with outward rounding. They belong to Section 16 of the paper in the main branch.
Work in progress: nothing on this branch is a result, and it is not part of a release. Every job first runs its controls and stops if one of them fails.

`one/run.py`, `two/run.py`: controls, then ranges of a parameter k with a time limit per piece. `SHARD=i/n` selects every n-th piece.
