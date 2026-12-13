"""Exact finite checks of Treatise I, Arts. 281 and 329–330. Standard library only."""
from fractions import Fraction as F
from itertools import combinations,product

# In a single loop with two unequal resistors and the same series EMF
# interchanged between branches, measured current magnitudes agree.
a,b,E=F(1),F(2),F(3)
assert E/(a+b)==E/(b+a)
assert E*b/(a+b)!=E*a/(b+a)
print('Art. 281 two branches: current',E/(a+b),'voltages',E*b/(a+b),E*a/(b+a))

def check(a,r,K):
    # K below means 4π times Maxwell's small k. Set E0 = 1.
    n=len(a)
    R=sum(x*y for x,y in zip(a,r))
    C=1/sum(x*y for x,y in zip(a,K))
    tau=[x/y for x,y in zip(r,K)]
    w=[C*x*y for x,y in zip(a,K)]
    m=C*R
    assert sum(w)==1 and m==sum(x*y for x,y in zip(w,tau))
    # Test eq24 as a linear form, using every coordinate vector.
    A=[x*y/R-z for x,y,z in zip(a,r,w)]
    D=[F(0)]*n
    bad=D.copy()
    V=F(0)
    for i,j in combinations(range(n),2):
        c=C/R*a[i]*a[j]*(K[j]/r[j]-K[i]/r[i])
        g=c*r[i]*r[j]
        h=c/(r[i]*r[j])
        D[i]+=g
        D[j]-=g
        bad[i]+=h
        bad[j]-=h
        V+=w[i]*w[j]*(tau[i]-tau[j])**2
    assert D==A and sum(A)==0
    area=sum(x*y for x,y in zip(A,tau))
    rhs29=-sum(x*y*(t/R-C) for x,y,t in zip(a,r,tau))
    rhs30=sum(x*y**2/z for x,y,z in zip(a,r,K))/R-C*R
    rhs31=-V/m
    assert rhs29==rhs31==-rhs30==-area and area>=0
    return A,bad,rhs29,rhs30,rhs31

def f(xs):return list(map(F,xs))
q=check(f([1,1]),f([1,4]),f([1,1]))
print('Art. 329 two layers: eq24 vs 1892 note coefficients',q[:2])
print('Art. 330 two layers: eq29, printed 1873 eq30, eq31',q[2:])
assert q[1][0]==q[0][0]/16
total=miss=0
for x in product((F(1),F(2),F(3)),repeat=9):
    A,bad,*_=check(x[:3],x[3:6],x[6:])
    total+=1
    miss+=int(A!=bad)
print('Three-layer inputs:',total,'disagreements with printed 1892 note:',miss)
