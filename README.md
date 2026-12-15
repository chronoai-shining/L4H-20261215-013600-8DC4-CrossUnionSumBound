# A sum bound and equality consequence for cross-union families

## Original statement

Nonempty cross-union families have total size at most $2^n$. At equality some pair of members, one from each family, has a union of size $n-1$.

## Source or original work

Peter Frankl and Jian Wang establish this result or give its application in the fixed edition.

## Definitions and assumptions

The ground set is the labeled finite set of the indicated size. A family consists of distinct subsets. Degrees count family members containing the point. Choices of members allow repetition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The Minimum Degree of Four-wise Union Families

https://arxiv.org/pdf/2612.09658v1

File SHA-256: 8ea0b08f718add929d01346db26b05f2f97e18e9dbec32cada4c351dac46649c

Section 2, Observation 2.6, page 3

Observation 2.6 . Suppose that $\varnothing\neq\mathcal{G},\mathcal{H}\subset 2^{X}$ are cross-union. Then $|\mathcal{G}|+|\mathcal{H}|\leq 2^{|X|}.$ (2.2) Moreover, in the case of equality there exist $G\in\mathcal{G}$ and $H\in\mathcal{H}$ with $|G\cup H|=|X|-1$ .
