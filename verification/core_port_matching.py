"""Port cyclic-order matching for the variable gadget (obligation A7).

The variable gadget of Champseix, Galby, Munaro and Ries is the wheel W4: the
four-cycle a-b-c-d-a plus a hub e joined to all four rim vertices.  Its four
terminals are the four cycle edges, and their polarities alternate around the
cycle:

    ab negative,  bc positive,  cd negative,  da positive.

To substitute the gadget into a planar embedding of the variable-clause
incidence graph I(phi), the connectors leaving the gadget must meet the
terminals in the cyclic order that the embedding prescribes at the variable
vertex, with matching polarities.  A terminal may host at most one connector,
and unused terminals are simply left free.

The alternating structure is a real constraint.  A variable with two positive
and two negative occurrences whose rotation reads (+, +, -, -) could not be
matched, because the gadget only ever offers (-, +, -, +).  This script
enumerates every rotation that can actually occur and checks matchability, and
also confirms that the unmatchable pattern needs four occurrences and is
therefore excluded by the source problem's occurrence bound.

Source problem: Dahlhaus et al.'s Planar Exactly 3-Bounded 3-SAT, each variable
in exactly three clauses with mixed polarities ({p, n} = {1, 2}); more
generally, every rotation with p + n <= 3 and p, n <= 2 is checked here.

Standard library only.
"""

from itertools import permutations

# Terminals in cyclic order around the rim, with polarities.
# True = positive terminal, False = negative terminal.
TERMINALS = [("ab", False), ("bc", True), ("cd", False), ("da", True)]


def rotations(seq):
    return [tuple(seq[i:] + seq[:i]) for i in range(len(seq))]


def cyclic_subsequences(terminals, k):
    """All size-k selections of terminals, each as a cyclic sequence in rim order.

    Choosing a subset of a cyclic sequence and reading it in the induced order
    gives a cyclic sequence; that is what a connector assignment sees.
    """
    n = len(terminals)
    out = []
    for mask in range(1 << n):
        if bin(mask).count("1") != k:
            continue
        pick = [terminals[i] for i in range(n) if mask >> i & 1]
        out.append(tuple(pick))
    return out


def matchable(pattern, orientations=("forward", "reversed")):
    """Can a rotation with this cyclic polarity pattern be hosted?

    `pattern` is a tuple of booleans in the cyclic order of the rotation at the
    variable vertex.  W4 admits the automorphism a<->b, c<->d, which preserves
    both polarity classes (ab->ab, bc->da, cd->cd, da->bc) and reverses the rim
    orientation, so both orientations of the gadget are available.
    """
    k = len(pattern)
    if k == 0:
        return True, "no occurrences"
    for orient in orientations:
        rim = TERMINALS if orient == "forward" else list(reversed(TERMINALS))
        for pick in cyclic_subsequences(rim, k):
            pols = tuple(p for _, p in pick)
            for rot in rotations(list(pols)):
                if rot == pattern:
                    names = [nm for nm, _ in pick]
                    return True, f"{orient} rim, terminals {names}"
    return False, "no assignment"


def show(pattern):
    return "(" + ",".join("+" if p else "-" for p in pattern) + ")"


def distinct_cyclic_patterns(p, n):
    """Distinct cyclic words with p positives and n negatives."""
    if p + n == 0:
        return [()]
    seen, out = set(), []
    for perm in set(permutations([True] * p + [False] * n)):
        key = min(rotations(list(perm)))
        if key not in seen:
            seen.add(key)
            out.append(perm)
    return out


def main():
    print("Terminals in rim order:",
          " ".join(f"{nm}{'+' if p else '-'}" for nm, p in TERMINALS))
    print("Polarities alternate around the rim.\n")

    print("Rotations that can actually occur (p + n <= 3, p <= 2, n <= 2)")
    bad = []
    for total in range(0, 4):
        for p in range(0, min(total, 2) + 1):
            n = total - p
            if n > 2:
                continue
            for pattern in distinct_cyclic_patterns(p, n):
                ok, why = matchable(pattern)
                tag = "ok  " if ok else "FAIL"
                print(f"  {tag}  p={p} n={n}  {show(pattern)}  {why}")
                if not ok:
                    bad.append((p, n, pattern))
    assert not bad, f"unmatchable occurring rotations: {bad}"

    print("\nThe excluded case: four occurrences")
    any_bad = False
    for pattern in distinct_cyclic_patterns(2, 2):
        ok, why = matchable(pattern)
        tag = "ok  " if ok else "FAIL"
        print(f"  {tag}  p=2 n=2  {show(pattern)}  {why}")
        if not ok:
            any_bad = True
    assert any_bad, (
        "expected some 2-positive 2-negative rotation to be unmatchable; "
        "if none is, the occurrence bound is not what makes A7 work and the "
        "write-up must be corrected")
    print("  so the alternating rim cannot host every four-occurrence rotation;")
    print("  matchability relies on each variable occurring at most three times.")

    print("\nOrientation")
    only_fwd = [pat for total in range(4)
                for p in range(0, min(total, 2) + 1)
                for n in [total - p] if n <= 2
                for pat in distinct_cyclic_patterns(p, n)
                if not matchable(pat, ("forward",))[0]]
    print(f"  rotations needing the reversed rim: "
          f"{[show(p) for p in only_fwd] or 'none'}")
    print("  the automorphism a<->b, c<->d supplies the reversed rim when needed")

    print("\nClause gadget")
    print("  the friendship graph F3 has hub o and three triangles o-p_i-q_i;")
    print("  its three terminals are interchangeable by the full symmetric")
    print("  group on the triangles, including an orientation-flipping")
    print("  element, so any rotation of two or three connectors is hostable")
    print("  and a two-literal clause leaves one terminal for the false")
    print("  terminator.")

    print("\nAll checks passed.")


if __name__ == "__main__":
    main()
