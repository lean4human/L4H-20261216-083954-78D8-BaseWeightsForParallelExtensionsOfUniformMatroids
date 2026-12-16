# Base weight sums for parallel extensions of uniform matroids

## Original statement

For a parallel extension $M$ of a uniform matroid, let $S$ be its set of base sums under weights in an abelian group $G$, and let $H$ be the translation stabilizer of $S$. Then $|S|\ge |H|(1-r(M)+\sum_{Q\in G/H}r(w^{-1}(Q)))$.

## Source or original work

Matt DeVos, Luis Goddyn and Bojan Mohar prove the restricted sumset bound in Theorem 1.3 and identify this matroid interpretation after Conjecture 1.13.

## Definitions and assumptions

There are finitely many nonempty classes. An independent set uses at most one element of each class and has size at most the uniform rank. Weights can differ within a class.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Bases of many weights

https://web.archive.org/web/20241212173433id_/http://www.openproblemgarden.org/op/bases_of_many_weights

File SHA-256: dcf87deeb41b4d8ce2924f7e3ff445e88bfeba922bf7d7392b2c204097dbf1b2

Open Problem Garden, node 369, Discussion, parallel extensions of uniform matroids

DeVos, Goddyn, and Mohar have proved this conjecture in the special case when the underlying matroid is obtained from a uniform matroid by adding parallel elements, but apart from that, little is known.
