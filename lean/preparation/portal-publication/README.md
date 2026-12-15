# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A finite search for divisible Fibonacci square sums

## Original statement

    For each $k\ge1$ there is a least positive $d$ returning the pair $(F_d,F_{d+1})$ to $(0,1)$ modulo $k$. Then $F_{j+d}\equiv F_j\pmod k$ for every $j\ge0$, and a qualifying block exists if and only if one starts at $1\le i\le d$.

## Source or original work

    OEIS A403235, revision fifteen, December 2026. The entry lists Ctibor O. Zizka as its author.

## Definitions and assumptions

    Let $F_0=0$, $F_1=1$ and $F_{j+2}=F_{j+1}+F_j$. A qualifying block has positive length $k$, starts at $i\ge1$ and satisfies $k\mid\sum_{j=0}^{k-1}F_{i+j}^2$.
