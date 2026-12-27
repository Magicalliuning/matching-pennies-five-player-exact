# Matching Pennies with Pairwise Shared Dice: Exact 5-Player Value and Odd-Player Product Bound 39/50

**Author:** Liuning Peng (ORCID: [0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782))

## Honest Completion Status

The general odd-player exact equality (`matching-pennies-pairwise-shared-dice`, all odd $n \ge 5$) remains **OPEN**. This repository contains two distinct results (and explicitly excludes any upstream `Statement.lean` placeholder containing `sorry`):

1. **Five-player exact value (computer-assisted proof, zero-float integer search):**
   Let $x$ be the unique root in $(0, 1)$ of $2x^5 = (1-x)^3(1+2x)^2$, and $p = 2x^2/(1+x)$. For the original measurable five-player game (all 10 shared dice allowed),
   $$\operatorname{value}(5) = x^3 p \in (0.13907686438003851829594,\; 0.13907686438003851829595).$$
   Independent full replay verified **37,456 roots / 1,943,751,443 nodes** across 7–10 active edges (80,468 + 10,155,711 + 1,634,991,725 + 298,523,539, zero unclosed, including exact retry receipt for deep handoff index 157049 / key 31561). **Note:** The five-player upper-bound search tree is **not** yet formalized in Lean 4.
2. **Universal odd-player product bound $2^n H T \le 39/50$ (`docs/UniversalBound.md`, `docs/Gap78.md`, `lean/`, `scripts/`):**
   Complete ladder of zero-float exact rational/Bernstein scripts (`15/16 -> 9/10 -> 7/8 -> 6/7 -> 21/25 -> 83/100 -> 41/50 -> 4/5 -> 79/100 -> 39/50 = 0.78`) giving $\min(H, T) \le \sqrt{(39/50) 2^{-n}}$. This product bound does not yield the exact 5-player value.
   Also includes 14+ self-contained Lean 4.33.1 proof modules (standard three axioms only, zero `sorry`, zero `native_decide`) formalizing the lower-bound construction, Finner inequality, scalar inequalities, and reductions.

## Prior-Art Attribution

- **Original background:** *Dicey Games*, LIPIcs LICS 2026, vol. 380, 23 (and `arXiv:2601.18303v2`, Fig. 9 & Conjecture 32 / LICS Conjecture 36).
- **Disproof of the fair-coin conjecture (NOT claimed as new here):** Wang (`zianyan233/dicey-matching-pennies-parity`, `doi:10.5281/zenodo.25133650`, $a=7/20, p=2254/4451 \Rightarrow 2476019/17804000 \approx 0.13907094$); and `@cole-dav` ($a=44/125, p=555632/1087073 \Rightarrow 295285625712/2123189453125$).
- **Merged upstream OMA reductions (2026-12-27):** `#381658`, `#382167`, `#382615`, `#382670` (none of which closes the full 5-player upper bound or general odd $n \ge 7$).

## Packaging Note

Upstream `Statement.lean` (containing `sorry`) is intentionally omitted from this public repository. Any file larger than 45 MB (if any) is excluded; `SHA256SUMS.txt` covers all included files.

## Verification

```bash
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (see `LICENSE`).

*AI assistance disclosure:* Search code, exact certificates, Lean 4 modules, and documentation were developed with substantial AI assistance; independent human peer review is not claimed.
