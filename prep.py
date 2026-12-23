# writes points_reader1.json: the six stored points of kk8/points_seven.json as coefficients in the reader's own basis, with the lemma parameters
import json,sys,numpy as np; sys.path[:0]=['.','../kk8']; import check,ops
J=json.load(open('../kk8/points_seven.json')); Bt=ops.basis_p(J['up']); B=check.pbasis(1); C=np.tensordot(Bt,B,((1,2),(1,2))); out={}
for k in 'abcdef':
    p=J['points'][k]; l0=p['N']+1; out[k]=dict(phi=[float(x) for x in np.array(p['phi'])@C],l0=l0,lemma=[float(x) for x in p['lemma'][str(l0)]])
json.dump(out,open('points_reader1.json','w')); print('basis change orthogonal up to',abs(C@C.T-np.eye(70)).max(),{k:(v['l0'],[round(x,4) for x in v['lemma']]) for k,v in out.items()})
