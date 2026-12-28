# Exact computations

Use Python 3.9 or newer without optimization. All checks use the standard library. Run these commands at the repository root.

```sh
python tests/verify.py
python calculations/returns/stream-test.py
python calculations/sign/sign-test.py
python calculations/visits/visits.py
```

| Paper | What the calculation checks | Expected output |
|---|---|---|
| [Rankings](../preprints/rankings/) | The finite ranking tests and rational-word checks | [Integer](../tests/berth-test.expected) and [rational](../tests/mooring-test.expected) |
| [Returns](../preprints/returns/) | Integer energy bounds for lengths 306 and 359 | [Two clocks](returns/stream-test.expected) |
| [Sign](../preprints/sign/) | The first 4,194,304 starts, an integer lower sum and rational bounds | [Time 27](sign/sign-test.expected) |
| [Visits](../preprints/visits/) | Disjoint representatives and missed visits on a fixed sample | [Six horizons](visits/visits.expected) |

To check all four computations against their saved outputs, run `python calculations/verify.py`. The return calculation calls two helpers in its own directory. The visits calculation stops when the chosen orbits repeat. Its termination has only been tested on the specified finite set. No simulation is used as a Lean axiom.
