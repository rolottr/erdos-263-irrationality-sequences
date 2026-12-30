# Gate-0 finite checks

The six packets use integers and rational arithmetic for the mathematical tests. Rounded decimals are for reporting. Every packet has a `verify.py`, an expected `constants.json` bound to the script digest, and a `--self-test` mode. The repository verifier works on temporary copies, reconstructs the constants, compares them byte for byte, and requires rejection of 20 planted faults together with successful restored controls.

| Packet | Finite coverage | Planted faults |
| --- | --- | --- |
| [jumps](jumps/verify.py) | CRT blocks of lengths 1 through 12, unit-depth histogram for reduced seeds up to denominator 32, first rises, rounding, synthetic records and window bounds | Shifted block, tightened jump inequality, zero tail |
| [orbits](orbits/verify.py) | Modular versus direct integer arithmetic for 450 reduced pairs through denominator 40, all 18,774 coprime pairs with $2\le p<q\le250$, six larger witnesses, four ramps, difference tests, a full period modulo 30,030 and seven convergents | Tight harmonic bound, wrong ramp, even CRT offset |
| [phase](phase/verify.py) | Seven-step word starting at index 9 and 648 rational probes. Python and [C++](phase/replay.cpp) reconstruct the same hexadecimal data from the seed. | Altered seed, narrower window |
| [window](window/verify.py) | Tail, gap, paired-loss, band and normalization examples | Floor, CRT and loss changes |
| [witnesses](witnesses/verify.py) | Five tail witnesses, a bounded search with numerator at most 25, a divisibility chain and CRT examples | Depth, slice count, chain length, seed and discrete identity changes |
| [digits](digits/verify.py) | Digit uniqueness, phase dependence, restricted orbit lengths and tail-gap comparisons | Branching, phase law, depth and gap changes |

For a reduced tail $u/v$, the pseudo-greedy digit is $b=\lfloor v/u+3/2\rfloor$. Subtracting $1/b$ gives $(bu-v)/(bv)$ before cancellation. In the denominator-250 scan every seed reaches numerator 1 within 17 steps, the last at $3/179$. This says nothing about arbitrary denominators. For the separate drift example at $40/49$ the code uses $\lfloor v/u\rfloor+1$.

The difference probes include rational model ratios which need not arise from integer denominators. For the model perturbation $2/(n+1)$ the checked second difference is $1/2-2/((n+3)(n+4)(n+5))$. The finite samples do not establish a limiting theorem. No packet certifies a proof or counterexample to the unrestricted problem.
