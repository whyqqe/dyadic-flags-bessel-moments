"""Independent finite stress tests for the dyadic flag calculations.
Use Python >=3.10 without -O. No external dependencies.
These checks do not prove any geometric, comparison, or all-order result.
"""
from math import comb
from functools import cache

def val(x):
    assert x
    return (x & -x).bit_length()-1

@cache
def sc(x):
    assert x
    bits=int(x<0)
    x=abs(x)
    p=2
    while p<=x:
        while x%p==0:
            bits^=1<<p
            x//=p
        p+=1
    return bits

def level(j):return j-j.bit_count()
def cols(m,eps,c=None):
    # Positive coordinates, including earlier generators lost to the relation.
    k=2*m+eps
    start=1-eps
    labels=range(start,m+1)
    def l(a):
        if c is not None and a<c:
            return level(m+1+a)-level(m+1+c)+level(m-c)
        return level(m-a)
    for b in labels:
        z={}
        for a in labels:
            x=2*a+eps
            t=(sc((-1)**(a+1)*2*x) if eps else sc((-1)**(m-a))) if a==b else 0
            for u in (b,-b-eps):
                if u==a:continue
                d=abs(u-a)
                step=d+val(comb(m-a if u>a else m+eps+a,d))+l(b)-l(a)
                assert step>=1
                if step==1:t^=sc(-x)^sc(2*(u-a))
            if t:z[a]=t
        yield b,z

def push(rows,v):
    z=0
    while v:
        i=(v & -v).bit_length()-1
        z^=rows[i]
        v&=v-1
    return z

def odd(m,c=None):
    A=dict(cols(m,1,c))
    N={b:sum(1<<a for a,t in z.items() if t&4)for b,z in A.items()}
    pairs=list(range((m-1)%2,m,2))
    tau=sc((-1)**(m-1))
    for a in pairs:
        u,v=A[a],A[a+1]
        assert u.get(a,0)^v.get(a,0)==tau
        assert u.get(a+1,0)^v.get(a+1,0)==tau
        assert u.get(a,0)^v.get(a+1,0)==sc(-(2*a+1)*(2*a+3))
    if m%2==0:assert A[0].get(0,0)==tau
    j=pairs[0] if c is None else c
    rad=(1 if m%2==0 and c is None else 3<<j)
    assert push(N,rad)==0
    if c is None:
        v=1<<m
        for _ in range(m):v=push(N,v)
        assert v==rad
        return
    for a in range(m+1):
        if a<c:assert all(a-(a%2==m%2 and a>0)<=i<=c+1 for i in A[a])
        if a>c+1:assert all(c<=i<=a+int(a%2!=m%2) for i in A[a])
    for a in (c-2,c+2):
        if a in pairs:
            assert ((push(N,3<<a)>>c)&3) in (1,2)
    if c==1:assert (N[0]>>1)&3 in (1,2)
    for block in (set(range(c)),set(range(c+2,m+1))):
        if not block:continue
        v=1<<(min(block) if 0 in block else max(block))
        mask=sum(1<<i for i in block)
        for _ in range(len(block)-1):v=push(N,v)&mask
        assert v and not push(N,v)&mask

def even(m):
    C=dict(cols(m,0))
    for b,z in C.items():
        r={}
        if (m-b)%2:r[b]=1
        d=1
        while d<b:
            t=sc(-(b-d))^sc(d)
            if t:r[b-d]=t
            d*=2
        assert r==z
    if m%2==0:
        for b,z in C.items():
            u=0
            for a,t in z.items():
                if a&(a-1)==0:u^=t
            assert u==int(b&(b-1)==0)
    else:assert C[1]=={}
    return C

def closure(C,b):
    R={}
    todo=[1<<b]
    while todo:
        v=todo.pop()
        while v:
            j=v.bit_length()-1
            if j in R:v^=R[j]
            else:break
        if not v:continue
        R[j]=v
        out={}
        while v:
            i=(v & -v).bit_length()-1
            v&=v-1
            for a,t in C[i].items():
                while t:
                    p=t & -t
                    out[p]=out.get(p,0)^(1<<a)
                    t^=p
        todo.extend(out.values())
    return set(R)

def joint(k):
    def term(i):
        r=(i-1)//2-int(i%4==0)
        return r*(r+(-1)**i)//2
    return 1+sum(term(i) for i in range(3,k+1))

if __name__=='__main__':
    assert __debug__
    for m in range(3,55):
        odd(m)
        for a in range((m-1)%2,m,2):odd(m,a)
        even(m)
    print('All target pairs and both parities: m = 3..54 OK')
    for m in (60,61,125,126):
        C=even(m)
        for b in range(5,m+1):
            miss=set(range(2,b+1))-closure(C,b)
            if miss:assert miss=={49} and b==51
    print('Even vector closures including b = 51 OK')
    for a in [49,1681,57121]:
        assert sc(a)==0 and sc(a+1)==4
        for j in (2,3,4,5):
            b=a+j
            C={}
            for h in range(a,b+1):
                C[h]={h:h%2}
                for d in [1,2,4]:
                    if h-d>=a:C[h][h-d]=sc(-(h-d))^sc(d)
            assert (a in closure(C,b))==(j>2)
    print('Pell windows for 49, 1681, 57121 OK')
    assert joint(28)==771
    print('Joint counts',[(k,joint(k))for k in [21,24,28,50,100]])

