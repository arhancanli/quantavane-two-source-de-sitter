# checks the control runs: label 2 against the published enclosure 1.24 < f(2) < 1.53 and f(2) = 1.38716, label 5 against 4.17e-5 < f(5) < 5.69e-5, and a run with cut-offs that are too small must not certify a sign
import sys
def val(fn): l=[x for x in open(fn) if x.startswith('VALUE')]; assert len(l)==1; v=list(map(float,l[0].split()[2:])); return v
g,e=val(sys.argv[1])[:2]; f=g/2**10; assert abs(f-1.38716)<1e-3+e/2**10 and e/2**10<.2,(f,e)
g,e=val(sys.argv[2])[:2]; f=g/5**10; assert 4.17e-5<f<5.69e-5 and e<.3*g
assert 'F > 0 NOT certified' in open(sys.argv[3]).read()
for fn in sys.argv[4:]:                       # large labels: the error must be well below the value before the long jobs start
    g,e,h,k=val(fn); print(fn,'relative error of g %.3f, error of g\' times 0.065 over g %.3f'%(e/g,.065*k/g)); assert e+.065*k<.7*g
print('RESULT controls passed')
