# the system of Lemma 26 with F0=1.  sk, sg = signs of k, g; k, g = |k|, |g|; m = n2, n = n3; x1, x2, x3 = xi_i; v = u/beta; y = beta^2; o = |O|; e = 1-h; W = 4L-T-o^2; L = Lambda; every line is zero at a solution (rank2_system.py)
B    18*L - e*t
X1   x1 - (1-e-k^2*R-g^2*S)
X2   x2 - (1-e-k^2*R+g^2*S)
X3   n^2*x3*(x3-(1-e+k^2*R-g^2*S)) - W
W    W + T + o^2 - 4*L
U    v*(1+k^2) - (1-e-k^2*R)
TR   e*(2-e) - 6*L - T - o^2 - k^2*R^2 - g^2*S^2 - y*g^2*(p^2+m^2)
R    R - (p^2*x1+m^2*x2-n^2*x3+y*v)
S    S - (p^2*x1-m^2*x2+n^2*x3)
BI   t - (1-e+p^2*x1+m^2*x2+n^2*x3+y*v)
TD   t - (1+4*L+T+o^2+p^2*x1^2+m^2*x2^2+n^2*x3^2+y)
Z2   k^2*(p^2+m^2+n^2+y*v^2+R^2) - 2*L - 2*m*sk*k*(p+sg*g*n)
Z3   g^2*((p^2+m^2)*(1+y)+n^2+S^2) - W - o^2 - 2*n*sg*g*(p+sk*k*m)
Q1   p^2*((1-x1)*(1+x1)+k^2+g^2*(1+y)) - 8*L - 2*p*(sk*k*m+sg*g*n)
Q2   m^2*(1-x2^2+k^2+g^2*(1+y)) - 8*L - 2*m*sk*k*(p+sg*g*n)
Q3   n^2*(1-x3^2+k^2+g^2) - 6*L - o^2 - 2*n*sg*g*(p+sk*k*m)
H4   y*(1+g^2*(p^2+m^2)) - y*v*(1-e-k^2*R) - W
WK   W^2 - y*o^2*n^2*x3^2
TO   T*o - (4*L-T)*g*n
# consequences of the lines above (sums and completed squares)
E11  p^2*(1-x1)*(1+x1) - 2*L - T - (sk*k*m-sg*g*n)^2 - (sk*k*n-sg*g*m)^2 - k^2*y*v^2 - g^2*y*m^2 - k^2*R^2 - g^2*S^2
E22  m^2*(1-x2^2+g^2*(1+y)) - 6*L - k^2*(p^2+n^2+y*v^2+R^2)
E33  n^2*(1-x3^2+k^2) - 2*L - T - o^2 - g^2*((p^2+m^2)*(1+y)+S^2)
D3   (p-sk*k*m)^2 + (m-sk*k*p)^2 - 12*L - T - g^2*n^2 - g^2*S^2 - p^2*x1^2 - m^2*x2^2
D2   (p-sg*g*n)^2 + (n-sg*g*p)^2 + g^2*y*p^2 - 12*L - o^2 - k^2*(m^2+y*v^2) - k^2*R^2 - p^2*x1^2 - n^2*x3^2
A1   2*p^2*x1 - R - S + y*v
A2   2*m^2*x2 - t + (1-e) + S + y*v
A3   2*n^2*x3 - t + (1-e) + R
Z2s  sk*k*(p*(m-sk*k*p)+m*(p-sk*k*m)) + 2*L + 2*sk*sg*k*g*m*n - k^2*(n^2+y*v^2+R^2)
Z3s  sg*g*(p*(n-sg*g*p)+n*(p-sg*g*n)) + W + o^2 + 2*sk*sg*k*g*m*n - g^2*(y*p^2+m^2*(1+y)+S^2)
A3a  4*n^2*x3*(x3*n^2) - (t-1+e-R)^2
