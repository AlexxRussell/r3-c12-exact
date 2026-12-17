"""Arithmetic and path regressions for the analytic two-hole argument."""
if not __debug__: raise RuntimeError('Run without optimization')

from math import comb


def cycle(first, second):
    assert first[0] == second[0] and first[-1] == second[-1]
    walk = first[:-1] + second[:0:-1]
    assert len(set(walk)) == len(walk) == 12


def check():
    assert comb(14, 2) - (56 - 2 + 1) == 36
    assert comb(13, 2) - (56 - 2) == 24
    assert 2 + 2 * 5 + comb(5, 2) == 22 < 24
    assert 2 * 6 - 3 < 3 * 4
    assert 5 + 2 == 4 + 3 == 7
    assert 6 + 2 == 8

    # Letters encode distinct vertices, digits are fresh internal labels.
    cycle("q1a2bk", "q3c4d5ek")
    cycle("uA1B2Ck", "uD3E4Fk")
    cycle("ta1de2q", "tlb3c4q")
    cycle("tde1a2q", "tlb3c4q")
    cycle("tdeu", "tlA1B2C3Du")
    cycle("tadebu", "tlA1B2Cu")
    cycle("ta1de2bu", "tlA3Bu")
    cycle("p1a2b3cu", "pld4eu")
    print("Two-hole arithmetic and 8 cycle lengths and injections passed. Profiles 0.")


if __name__ == "__main__":
    check()
