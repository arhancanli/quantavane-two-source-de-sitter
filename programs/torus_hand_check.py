"""The O4/D6 solution on the torus with plain arithmetic: the 24 equations as printed in the paper, both sides, with the printed twelve-decimal numbers.
Components fixed by three linear equations: H136=-c k, H236=nu k, F13=-c q, F23=nu q, F1345=nu w, F2345=c w."""
NUM='''al=16.806086159491 nu=-2.779260622162 c=4.396367579008 k=-1.027337516156 q=-1.259084418664 w=0.062366757896
H125=-1.667500980496 H135=-9.126632230674 H156=-2.911582891360 H235=10.283749116566 H256=5.139322075341 F15=-2.283808286405
F25=3.208383203617 F35=-0.003152113277 F16=7.612297329747 F26=10.648043720541 F36=-1.376077160587 F1245=1.713740381342
F1246=-0.414829026187 F1234=0.063636091521 F1346=0.624297352457 F2346=-14.970906100255 t4=489.009098348830 t6=-25.656155980087'''
DEFS=[ # squares of the contractions with e1..e6
 ('h1','H125**2+H135**2+H156**2+c**2*k**2'),('h2','H125**2+H235**2+H256**2+nu**2*k**2'),('h3','H135**2+H235**2+(c**2+nu**2)*k**2'),
 ('h5','H125**2+H135**2+H156**2+H235**2+H256**2'),('h6','H156**2+H256**2+(c**2+nu**2)*k**2'),('HH','h5+(c**2+nu**2)*k**2'),
 ('F2F2','F15**2+F25**2+F35**2+F16**2+F26**2+F36**2+(c**2+nu**2)*q**2'),('F4F4','(c**2+nu**2)*w**2+F1245**2+F1246**2+F1234**2+F1346**2+F2346**2'),
 ('g1','F15**2+F16**2+c**2*q**2+nu**2*w**2+F1245**2+F1246**2+F1234**2+F1346**2'),('g2','F25**2+F26**2+nu**2*q**2+c**2*w**2+F1245**2+F1246**2+F1234**2+F2346**2'),
 ('g3','F35**2+F36**2+(c**2+nu**2)*(q**2+w**2)+F1234**2+F1346**2+F2346**2'),('g4','F4F4'),('g5','F15**2+F25**2+F35**2+(c**2+nu**2)*w**2+F1245**2'),
 ('g6','F16**2+F26**2+F36**2+F1246**2+F1346**2+F2346**2'),('B4','t4+t6+F2F2+F4F4')]   # B4 = 4B
EQ=[ # (name, left, right)
 ('4 Lam','4','t4+t6-F2F2-F4F4'),
 ('dilaton','3*F2F2+F4F4','2*HH+t4+3*t6'),
 ('dF2 on 456','nu*F16+c*F26','-t6'),
 ('dF4-H F2 on 12356','t4','H235*F16-H135*F26+H125*F36-al*F2346-c*q*H256-nu*q*H156-nu*k*F15-c*k*F25'),
 ('F2 equation','al*F15','H125*F1245+nu*w*H135+c*w*H235-c*k*F1346+nu*k*F2346'),
 ('H equation e24','al*H125','F15*F1245+F16*F1246-F36*F2346+c*q*F1234-c*w*F35'),
 ('H equation e34','al*H135','F16*F1346+F26*F2346+nu*w*F15+c*w*F25'),
 ('H equation e46','al*H156','nu*q*F2346-c*q*F1346'),
 ('H equation e14','nu*q*F1234','F25*F1245+F26*F1246+F36*F1346+nu*w*F35'),
 ('Einstein 15 and 25','q*F35','w*F1234'),
 ('Einstein 12','nu*c*(1+k**2+q**2-w**2)','H135*H235+H156*H256+F15*F25+F16*F26+F1346*F2346'),
 ('Einstein 13','F15*F35+F16*F36','H125*H235+F1246*F2346+c*w*F1245'),
 ('Einstein 16','H125*H256','F1234*F2346-c*q*F36'),
 ('Einstein 23','-(F25*F35+F26*F36)','H125*H135+F1246*F1346+nu*w*F1245'),
 ('Einstein 26','H125*H156','F1234*F1346-nu*q*F36'),
 ('Einstein 35','F1234*F1245','k*(nu*H256-c*H156)+q*(nu*F25-c*F15)'),
 ('Einstein 36','H135*H156+H235*H256','q*(nu*F26-c*F16)-F1234*F1246'),
 ('Einstein 56','k*(c*H135-nu*H235)','F15*F16+F25*F26+F35*F36+F1245*F1246+w*(nu*F1346+c*F2346)'),
 ('Einstein 11','2*(nu**2-al**2)','2*(h1+g1+t6)-B4'),
 ('Einstein 22','2*c**2','2*(h2+g2+t6)-B4'),
 ('Einstein 33','0','2*(h3+g3+t6)-B4'),
 ('Einstein 44','2*(al**2-nu**2-c**2)','2*(g4+t4)-B4'),
 ('Einstein 55','-2*((al+nu)**2+c**2)','2*(h5+g5)-B4'),
 ('Einstein 66','0','2*(h6+g6)-B4')]
def values():
    v={a.split('=')[0]:float(a.split('=')[1]) for a in NUM.split()}
    for n,s in DEFS: v[n]=eval(s,{},v)
    return v
if __name__=='__main__':
    v=values(); worst=0
    print('  '.join('%s=%.6f'%(n,v[n]) for n,_ in DEFS),' B=%.6f'%(v['B4']/4))
    for n,l,r in EQ:
        x,y=eval(l,{},v),eval(r,{},v); worst=max(worst,abs(x-y)); print('%-20s %16.9f %16.9f   difference %8.1e'%(n,x,y,x-y))
    print('RESULT equations',len(EQ),'unknowns',len(NUM.split()),'largest difference %.1e'%worst,'below 1e-9:',worst<1e-9)
