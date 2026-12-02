"""Prove the elliptic Hermite remainder vanishes using two packed integers.

This independent certificate consumes only operator.json. Signed arithmetic and
its coefficientwise absolute majorant are evaluated by the same recurrence.
The output bounds give deterministic characteristic-zero polynomial identity
tests. No primitive or intermediate numerator tables are supplied.
"""

import argparse
import json
from pathlib import Path
import time

from flint import fmpz, fmpz_poly


N=6
ZERO=fmpz_poly()
ONE=fmpz_poly([1])
U=fmpz_poly([0,1])


class Jet:
    """Polynomial in u with Taylor coefficients (through order five) in z."""
    def __init__(self,data):
        self.data=data+[ZERO]*(N-len(data))

    @staticmethod
    def constant(x):
        return Jet([x if isinstance(x,fmpz_poly) else fmpz_poly([x])])

    def __add__(self,other):
        if not isinstance(other,Jet): other=Jet.constant(other)
        return Jet([x+y for x,y in zip(self.data,other.data)])
    __radd__=__add__

    def __mul__(self,other):
        if not isinstance(other,Jet):
            return Jet([x*other for x in self.data])
        return Jet([sum((self.data[i]*other.data[n-i] for i in range(n+1)),ZERO)
                    for n in range(N)])
    __rmul__=__mul__

    def dz(self):
        return Jet([self.data[i]*i for i in range(1,N)])


def evaluate(c,s,z,major):
    """Change every subtraction to addition to bound every expansion coefficient."""
    neg=1 if major else -1
    Z=Jet([fmpz_poly([z]),ONE])
    u=Jet.constant(U)
    t=(s+neg)**2
    a,b=1+neg*t,2*t
    e=Z*Z*(neg*4)+neg*t
    R=u*u*(a*a)+u*(a*b+e*(neg*2*a)+b*b)+e*(a+b+e)
    V=(1+u*(neg*4))*((u+Z*Z*4)*(u+Z*Z*4)+Z*Z*(neg*4))
    RV=R*V
    q=Z*RV*2
    p=(1+Z*(neg*2))*(1+u*(neg*4))*(u+Z*2+Z*Z*4)
    rg=R.dz()*V
    vg=R*V.dz()
    H=ZERO
    for i,block in enumerate(c):
        op=fmpz(0)
        for row in reversed(block):
            y=fmpz(0)
            for entry in reversed(row):
                y=y*s+(abs(entry) if major else entry)
            op=op*z+y
        H+=q.data[0]**(5-i)*p.data[0]*op
        if i<5:
            p=q*p.dz()+neg*(RV*(2*(i+1))+Z*rg*(2*(i+1))+Z*vg*(2*i+1))*p
    lead=RV.data[0]
    A=lead*2
    G=neg*(R.data[0].derivative()*V.data[0]*10+R.data[0]*V.data[0].derivative()*9)
    h=[H[j] for j in range(28)]
    for k in range(23,-1,-1):
        # The signed top pivot is (2k-47)[u^5]RV. The leading relation is
        # independent of parameters because deg R=2 and deg V=3.
        pivot=(abs(2*k-47) if major else 2*k-47)*lead[5]
        if not major:
            assert pivot==k*A[5]+G[4] and pivot
        top=h.pop()
        h=[y*pivot for y in h]
        for j in range(max(0,k-1),k+4):
            power=j-k
            weight=k*A[power+1]+(G[power] if power>=0 else 0)
            h[j]+=neg*top*weight
    return h


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bounds-only',action='store_true')
    args=parser.parse_args()
    data=json.loads(Path(__file__).with_name('operator.json').read_text())
    first=max(evaluate(data,fmpz(1),fmpz(1),True)).bit_length()+1
    s=fmpz(2)**first
    t=time.monotonic()
    second=max(evaluate(data,s,fmpz(1),True)).bit_length()+1
    print(f's=2^{first}, z=2^{second}; majorant passes: {time.monotonic()-t:.2f}s',flush=True)
    if args.bounds_only:
        return
    terminal=evaluate(data,s,fmpz(2)**second,False)
    assert terminal==[0,0,0,0], 'A cleared Hermite residual is nonzero'
    print(f'Four packed integer residuals are exactly zero. Runtime {time.monotonic()-t:.2f}s.')


if __name__=='__main__':main()
