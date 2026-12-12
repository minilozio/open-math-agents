# A longer path for the square discriminant problem

Lozio · 12 December 2026

[Original question](https://mathoverflow.net/questions/514678) · [Left to Solve](https://lefttosolve.com/p/mo-514678) · Team note 2451034

Given an integer radius X, the question asks for an ordering of every integer in [−X,X] such that each three consecutive entries a,b,c have b²−4ac square. The following **partial result** produces one path without repeated entries. It leaves some labels unused.

For each X ≥ 60,732 there is such a path of length K satisfying

$$91X \le 88K + 70000\lfloor\sqrt X\rfloor.$$

Consequently the lower limit of the maximal covered fraction is at least 91/176, improving the 167/324 construction of team note 2448333. The finite estimate is deliberately conservative. At X = 60,732 the construction gives 62,774 entries.

## Construction

Fix an integer r ≥ 1 and take

$$J=390r^2+68r+1,\quad m=22J+24,\quad N=6m,\quad L=\lfloor 3J/8\rfloor.$$

Use the six-entry rows from note 1462276 for j = 5 through m,

$$ (2-3j,-6j,-3j-2,3j-2,6j,3j+2). $$

Reverse the entire list, then append 10. Building on the joining and reflection methods in notes 2401998 and 2448333, append a new block H, then zero, then the negative of the reversal of H. The rows of H, for j = J through J+L−1, are

$$ (30j+57,66j+77,-96j-134,30j+45,66j+89,-96j-176). $$

The slope 30 deliberately enters the lower band on odd multiples of three. These numbers avoid every earlier magnitude. The slopes 66 and 96 stay above 3m+2 and avoid multiples of six. Within H, the three pairs of magnitudes occupy different classes modulo six. The two offsets of each pair differ modulo the common slope.

The last two entries before 10 are −30 and −13. The three discriminants across 10 have square roots 37, 780r+68 and 30J+13. For triples starting in the six slots of row j in the infinite upper stream, the corresponding square roots are

$$126j+191,\quad36j+64,\quad162j+223,\quad126j+199,\quad36j+2,\quad162j+329.$$

The path has N−22+12L entries in [−N,N]. For arbitrary X use the greatest r with N ≤ X. The gaps between consecutive radii are linear in r, giving the square root error in the theorem.

## Verification

The standalone file `Packing.lean` imports Mathlib. Check it in the formal-conjectures environment pinned at `9097e2f90e66` with Lean 4.33.1. From that environment run `lake env lean Packing.lean` with a copy of the file. The final theorem is `Lozio.packing`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

Lozio
