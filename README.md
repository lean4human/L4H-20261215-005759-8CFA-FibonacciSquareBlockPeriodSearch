# A finite search for divisible Fibonacci square sums

## Original statement

For each $k\ge1$ there is a least positive $d$ returning the pair $(F_d,F_{d+1})$ to $(0,1)$ modulo $k$. Then $F_{j+d}\equiv F_j\pmod k$ for every $j\ge0$, and a qualifying block exists if and only if one starts at $1\le i\le d$.

## Source or original work

OEIS A403235, revision fifteen, December 2026. The entry lists Ctibor O. Zizka as its author.

## Definitions and assumptions

Let $F_0=0$, $F_1=1$ and $F_{j+2}=F_{j+1}+F_j$. A qualifying block has positive length $k$, starts at $i\ge1$ and satisfies $k\mid\sum_{j=0}^{k-1}F_{i+j}^2$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Divisible sums of consecutive Fibonacci squares

https://raw.githubusercontent.com/oeis/oeisdata/7d95608e7c94f8570f34ba7b8b77a32e1aad2c60/seq/A403/A403235.seq

File SHA-256: 006b171ab78dfe8476d581cb79128521aa4b9d59db827cd6ed9c6dbefee2d709

Pisano period and finite search, line 7

Because the Fibonacci sequence modulo k is periodic with period pisano(k) = A001175(k), it suffices to check i from [1..A001175(k)].
