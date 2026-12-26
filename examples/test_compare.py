"""Regression tests and independent finite coefficient comparisons."""
import unittest
from itertools import combinations_with_replacement, product
from fractions import Fraction as Q
from math import factorial
from compare import check


def coefficients(x, r):
    a = [Q(1)]
    for v in x:
        b = [Q(0)]*(len(a)+r)
        for k,u in enumerate(a):
            for j in range(r+1):
                b[k+j] += u*Q(v)**j/factorial(j)
        a = b
    return a


class Tests(unittest.TestCase):
    def test_boundaries(self):
        for x,y in (([],[]), ([],[1]), ([1],[1,0]), ([15,2,2],[9,9,1]),
                    ([9,2,2],[6,6,1]), (["1/3", "2/3"], ["0.5","0.5"])):
            self.assertTrue(check(x,y)[0], (x,y))
        for x,y in (([1],[]), ([1,1],[3]), ([2,2],[1,3]), ([6,6,1],[9,2,2])):
            self.assertFalse(check(x,y)[0], (x,y))
        self.assertIn("t=3 ",check([6,6,1],[9,2,2])[1])
        with self.assertRaises(ValueError):
            check([-1],[3])

    def test_coefficients(self):
        xs = list(combinations_with_replacement(range(5),3))
        table = {x: [v for r in range(1,7) for v in coefficients(x,r)] for x in xs}
        for x,y in product(xs,repeat=2):
            ok,_ = check(x,y)
            if ok:
                self.assertTrue(all(a<=b for a,b in zip(table[x],table[y])),(x,y))
            self.assertEqual(ok,check([Q(u,7) for u in x],[Q(u,7) for u in y])[0])


if __name__ == "__main__":
    unittest.main()
