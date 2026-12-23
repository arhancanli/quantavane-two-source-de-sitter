# points_reader2.json = points_reader1.json + the N = 1 G2 point: z_i = 2^(-7/3)(1 + i sqrt 15), a solution of D_i W = 0 for W = 2(7 z^3 + 1): 6 i y z^2 = 7 z^3 + 1
import json,sys,numpy as np; sys.path[:0]=['.','../kk8']; import check,ops
from scipy.linalg import logm
J=json.load(open('../kk8/points_seven.json')); out=json.load(open('../reader1/points_reader1.json')); up,sx,s2,dr,sg7=J['signs']; ops.SGN=sg7; z=2**(-7/3)*(1+1j*15**.5); assert abs(6j*z.imag*z**2-7*z**3-1)<1e-13
S=ops.point(np.array([z]*7),None,up,sx,s2,dr); w,U=np.linalg.eigh(S); ph=(U*np.log(w))@U.T; B=check.pbasis(1); c=np.tensordot(B,ph,((1,2),(0,1))); print('log S in p up to',abs(np.tensordot(c,B,1)-ph).max()); out['n1']=dict(phi=[float(x) for x in c]); json.dump(out,open('points_reader2.json','w'))
