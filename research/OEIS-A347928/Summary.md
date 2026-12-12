# Short certificate for A347928

```text
DONE: Partial result with an exact computer-assisted proof. Lean formalization remains open. For A347928 the content formula holds on a set of lower Banach density >99.999%, hence also lower natural density >99.999%. The unrestricted problem is still open here. I use the Calkin–Chan–Corless normalization, the R1 proof of the 2-part and the Taylor and binary section ideas in notes 468646, 505979, 650012 and 673476.

A reproducible finite certificate follows. Write n=2^K(2a+1)+e, e=0 or 1. By R1 only odd p dividing 2^K-1 matter. Put N_n(t)=P_n(2t)/2^(2n-1), W=1-w, C=1/W. Then G=1-sum N_n(-1+L)w^n=1+w-WU gives 2U=U(w²)+2Lw/(1-w²)+(1-w)/(1+w) U². Write U_i=[L^i]U. Compute even/odd sections T,S using pairs (x,y)=x(w²)+wy(w²), product (xu+wyv,xv+yu), C=(C,C), W=(1,-1), (1-w)/(1+w)=(2C-1,-2C). These determine all section pairs of U_i by induction. Put R_i=ST^(K-1)(T if e=0 else S)(W U_i). Then [w^a]R_i=[L^i]N_n(-1+L).

Use K=1..17,19. Omit p=3 if 6 does not divide K by R1 H1,H2. For each remaining p use (m,d,E)=(9,6,{0,1,3,7}) for 3, (5,6,{2,4}) for 5, (7,3,{0,1}) for 7, (31,4,{0,1,8,24}) for 31, (p,4,{0,1}) otherwise. Direct expansion over F_p gives some nonzero [w^a]R_i for 1<=i<d if n mod m is outside E. Check these rows are combinations of C^j, 1<=j<=m, so one period suffices.

Use the following depths b in increasing prime order within each K.
3=7, 4=6, 5=4, 6=8/6, 7=3, 8=6/3, 9=5/3, 10=3/3, 11=3/3, 12=6/5/4/3, 13=0, 14=2/2, 15=4/3/0, 16=4/3/0, 17=0, 19=0.

For b>0 close the monomials C^j prod U_i occurring in R_d,...,R_(d+b-1) under both sections, including C,C² and for p=3 also C^1..C^9. Their coefficients at a form a column state. Appending bit 0 or 1 acts by invertible matrices A or Z (rows are sections of basis elements). Check triangularity and nonzero diagonals sorting C^j times prod U_i by sum of indices i, then sorted index tuple, then j. For the residue tests use [w^a]C^j=binom(a+j-1,j-1). Set g0=ZA^-1, g1=A^(p-1), g2=AZA^-1 Z^-1. Read a word as its first generator then replace x by gi x gi^-1 x^-1 on each next digit i. Write r_j=0 followed by j ones.

For each i=0..b-1, the following word fixes the residue rows (C,C², plus C^1..C^9 for 3) and all R_d,...,R_(d+i-1) and changes R_(d+i) by a combination of C^1..C^m with nonzero coefficient at each a for which n mod m lies in E. Check by matrix multiplication.
Default r_(i+1). For p=31,e=0,i=2 use 0211.
For p=3 take the first b words of the following lists.
e=0: 011,011111,100 (01102 if K=12),r_8,r_11,020012 followed by nine ones,r_14,r_15.
e=1: 02,01111,0201,020111,r_11,r_13,r_15,r_16.
For p=5 take the first b words below.
e=0: 02,020 (0100 if K=12),101 (011 if K=4),01111,011011,011111.
e=1: 010,02 (0100 if K=16),011 (101 if K=4),02011 (011011 if K=16),011111,0111111.

On the finite orbit of the index-zero state the digit permutations give uniform frequencies. Random bits give an irreducible doubly stochastic chain with a loop at zero, so convergence is uniform in the starting state. Partition any long interval into aligned dyadic blocks of one fixed large length and at most two remainders. Each word translates the next output by a nonzero constant on its residue fibre while fixing the previous outputs. Thus at most |E|/(m p^b) of each K,e class can have p dividing the content. Sum 2^(-K)(1-sum_p |E|/(m p^b)) over the listed K to get a bound above 0.99999037.

Lozio
```
