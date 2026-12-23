# Polynomials in several variables with exact rational coefficients (standard library only). Used by the two exact programs.
from fractions import Fraction as F

class Poly:
    names = ()
    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v}
    @staticmethod
    def of(x):
        return x if isinstance(x, Poly) else Poly({(0,) * len(Poly.names): F(x)})
    def __add__(self, o):
        r = dict(self.d)
        for k, v in Poly.of(o).d.items(): r[k] = r.get(k, 0) + v
        return Poly(r)
    __radd__ = __add__
    def __neg__(self): return Poly({k: -v for k, v in self.d.items()})
    def __sub__(self, o): return self + (-Poly.of(o))
    def __rsub__(self, o): return Poly.of(o) + (-self)
    def __mul__(self, o):
        r = {}
        for k, v in self.d.items():
            for l, w in Poly.of(o).d.items():
                m = tuple(i + j for i, j in zip(k, l)); r[m] = r.get(m, 0) + v * w
        return Poly(r)
    __rmul__ = __mul__
    def __truediv__(self, c): return self * (1 / F(c))
    def __pow__(self, n):
        r = Poly.of(1)
        for _ in range(n): r = r * self
        return r
    def diff(self, name):
        i = Poly.names.index(name)
        return Poly({k[:i] + (k[i] - 1,) + k[i + 1:]: v * k[i] for k, v in self.d.items() if k[i]})
    def subs(self, name, value):
        """replace one variable by a polynomial"""
        i = Poly.names.index(name); powers = [Poly.of(1)]; r = Poly()
        for k, v in self.d.items():
            while len(powers) <= k[i]: powers.append(powers[-1] * value)
            r = r + Poly({k[:i] + (0,) + k[i + 1:]: v}) * powers[k[i]]
        return r
    def reduce(self, name, square):
        """use name^2 = square"""
        i = Poly.names.index(name); r = Poly()
        for k, v in self.d.items(): r = r + Poly({k[:i] + (k[i] % 2,) + k[i + 1:]: v}) * Poly.of(square)**(k[i] // 2)
        return r
    def iszero(self): return not self.d

def variables(*names):
    Poly.names = names
    return [Poly({tuple(int(i == j) for j in range(len(names))): F(1)}) for i in range(len(names))]
