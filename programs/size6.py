"""size6.py: the algebra behind the size bound for the O6/D6 solutions (Section 3 of the paper). Standard library only.
  1. The formulas for t, T and p1^2 follow from the nine printed equations: exact, as polynomial identities at random rational points.
  2. The volume factors r1 and R r1: the frame of the paper as a 6x6 matrix, floating point, random parameters.
  3. The chain of inequalities r1 <= 4xA and r1 < t at the solution with r = -1/2 (printed digits) and the value of r1/t.
Usage: python3 size6.py"""
import random, math
from fractions import Fraction as Q
rnd = random.Random(23)

def eqs(r, s, A, C, F, p1, p3, h, k, m, t, T):          # left minus right side of the nine lines, in the printed order
    q = s*A*C
    return [t-T-4-F*F-2*p1*p1-p3*p3, h*h+k*k+2*m*m-F*F+6, C*C*(1+r*r)-2-2*m*m-p3*p3, A*A*(1+r)**2-s*s*C*C-4-m*m-p1*p1,
            s*s*C*C+2*q*(1-r)+m*m-2, 4*q*(1+r)+(2*A*A+C*C)*(1-r*r)-(k*k-h*h+t+T), A*(h+r*k)+F*p1, C*(h-r*k)+2*s*C*m+F*p3, m*F-s*C*p3]

ident = True
for _ in range(300):
    r, s, A, C, F, p1, p3, h, k, m, t, T = z = [Q(rnd.randint(-99, 99), rnd.randint(1, 60)) for _ in range(12)]
    e = eqs(*z); R = -r; u = 1-R; v = 1+R; q = s*A*C; x = v*q
    P = p1*p1-(u*u*A*A-6+2*x)
    dt = t-(h*h+2*u*A*A+C*C+4*q-2)
    dT = T-(2*R*u*A*A-R*R*C*C-4*R*q+2-k*k)
    ident &= P == -e[3]-e[4]
    ident &= 2*dt == e[0]-e[5]-e[1]-e[2]+2*P
    ident &= dT == dt-e[0]+e[1]+e[2]-2*P
control = (lambda z: z[10]-(z[7]**2+2*(1+z[0])*z[2]**2+z[3]**2+4*z[1]*z[2]*z[3]-1))
z = [Q(1)]*12; e = eqs(*z); P = z[5]**2-(4-6+2*2*z[1]*z[2]*z[3]*0+2*(1-z[0])*z[1]*z[2]*z[3])
ctl = 2*control(z) != e[0]-e[5]-e[1]-e[2]+2*(-e[3]-e[4])          # constant -1 instead of -2 must fail

def det(M):
    M = [row[:] for row in M]; n = len(M); d = 1.0
    for i in range(n):
        p = max(range(i, n), key=lambda j: abs(M[j][i]))
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for j in range(i+1, n):
            c = M[j][i]/M[i][i]
            for l in range(i, n): M[j][l] -= c*M[i][l]
    return d

def br(x, y):                                          # [X0,X1]=X2, [X0,X2]=-X1, [X1,X2]=-X0, columns X1, X2, X0, in each factor
    def one(a, b): return [-(a[2]*b[1]-a[1]*b[2]), a[2]*b[0]-a[0]*b[2], -(a[0]*b[1]-a[1]*b[0])]
    return one(x[:3], y[:3])+one(x[3:], y[3:])

worst = 0.0
for _ in range(200):
    R = rnd.uniform(.02, .98); s, A, C = (math.exp(rnd.uniform(-2, 2)) for _ in range(3)); q = s*A*C
    a, c, d = math.sqrt(R*q), math.sqrt(q), A*math.sqrt(R)
    I = [[1., 0, 0], [0, 1., 0], [0, 0, 1.]]
    plus = lambda i, f: [f*y for y in I[i]+I[i]]
    minus = lambda i, f: [f*y for y in I[i]]+[-f*y for y in I[i]]
    E = [plus(0, a), plus(1, a), plus(2, -s*A), minus(0, c), minus(1, c), minus(2, d)]          # e1, ..., e6 in terms of the X
    for i, j, f, l in [(4, 5, A, 0), (5, 3, A, 1), (3, 4, C, 2), (0, 5, -R*A, 4), (5, 1, -R*A, 3), (1, 0, -R*C, 2), (4, 0, s*C, 5), (1, 3, s*C, 5),
                       (3, 2, s*A, 4), (2, 4, s*A, 3), (2, 1, s*A, 0), (0, 2, s*A, 1)]:
        w = br(E[i], E[j]); worst = max(worst, max(abs(w[n]-f*E[l][n]) for n in range(6))/(1+max(abs(y) for y in w)))
    r1 = 8*s*A*A*C*math.sqrt(R)
    volM = 1/abs(det(E))                               # volume of M in the metric of the e_a, divided by the volume with orthonormal (X_i,0),(0,X_i)
    volO = 1/(a*a*s*A)                                 # the leaf along e1,e2,e3, divided by the volume with orthonormal (X_i,X_i)
    volD = 1/(c*c*s*A)                                 # the leaf along e3,e4,e5
    worst = max(worst, abs(volO/volM/r1-1), abs(volD/volM/(R*r1)-1))

r, s, A, C = -.5, 0.030074021755, 7.337093610798, 3.006427081480
F, p1, p3 = 6.750789511017, 3.073823905144, 3.048757138648
h, k, m = -4.838245791621, -4.020099753372, 0.040832920925
t, T = 2*A*p1+C*p3-F*h, 2*r*A*p1-r*C*p3-F*k
R = -r; q = s*A*C; x = (1+R)*q; r1 = 8*q*A*math.sqrt(R)
chain = 0 < x < 1 and (1-R)*A > 2 and r1 <= 4*x*A and t > 2*A*math.sqrt(6-2*x)+2*x-1 and r1 < t
close = max(abs(y) for y in eqs(r, s, A, C, F, p1, p3, h, k, m, t, T))
print('identities at 300 random rational points:', ident, '| control with a wrong constant fails:', ctl)
print('frame, brackets and volume factors, largest relative difference %.1e' % worst)
print('r = -1/2: x = %.6f, r1 = %.6f, t = %.6f, r1/t = %.6f, largest error in the nine lines %.1e' % (x, r1, t, r1/t, close))
print('168/(2 pi) = %.4f, so g_s <= 0.1 gives a length below %.4f l_s and |R6| above %.4f / l_s^2' % (168/2/math.pi, 16.8/2/math.pi, 9/(16.8/2/math.pi)**2))
print('RESULT identities exact:', ident, '| control fails:', ctl, '| volume factors r1 and R r1 to 1e-9:', worst < 1e-9, '| chain at r=-1/2:', chain and close < 1e-9)
