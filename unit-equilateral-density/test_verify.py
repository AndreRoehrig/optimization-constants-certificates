"""Targeted acceptance and rejection tests for the density certificate."""
import copy
from fractions import Fraction
import json
from pathlib import Path
import unittest

from verify import (ARG_SCALE, VALUE_SCALE, bessel_series, radius_bounds, RAD_SCALE,
                    shape, spectral_check, squared_distance, verify)

HERE = Path(__file__).resolve().parent


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((HERE/"certificate.json").read_text())

    def test_radii_and_bessel_at_one(self):
        lo, hi = radius_bounds((144,0))
        self.assertLessEqual(lo,RAD_SCALE)
        self.assertGreaterEqual(hi,RAD_SCALE)
        lo, hi = bessel_series(ARG_SCALE)
        self.assertLess(Fraction(3,4),Fraction(lo,VALUE_SCALE))
        self.assertLess(Fraction(hi,VALUE_SCALE),Fraction(49,64))

    def test_congruences(self):
        # Two congruent collinear quadruples and a noncollinear rhombus.
        p=[(i,0,0,0) for i in range(4)]+[(0,i,1,0) for i in range(4)]
        p += [(0,1,0,0),(1,1,0,0)]
        g=[[squared_distance(x,y) for y in p] for x in p]
        self.assertEqual(shape([0,1,2,3],g),shape([7,6,4,5],g))
        self.assertNotEqual(shape([0,1,2,3],g),shape([0,1,8,9],g))

    def test_modified_higher_moment(self):
        data=copy.deepcopy(self.data)
        term=next(term for term in data["patches"][0]["terms"] if term[0].bit_count()>=3)
        term[1]+=2 if term[1] == -1 else 1
        with self.assertRaisesRegex(ValueError,"higher-order"):
            verify(data,output=lambda *_:None)

    def test_invalid_spectral_floor(self):
        # J0(4) < -1/4; a checker sampling only at zero would miss this.
        with self.assertRaisesRegex(ValueError,"spectral floor"):
            spectral_check({(144,0):1},Fraction(-1,4))

    def test_too_strong_conclusion(self):
        data=copy.deepcopy(self.data)
        data["upper_bound"]="1/2"
        with self.assertRaisesRegex(ValueError,"density does not follow"):
            verify(data,output=lambda *_:None)


if __name__ == "__main__":
    unittest.main(verbosity=2)
