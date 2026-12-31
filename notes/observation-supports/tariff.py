"""Compute the three Gutenberg examples from the published tariff A.1."""
from itertools import product
def quote(n,g):
    u = 60*210*297*g+110_000_000
    capacity=min(20,11_600_000_000//u)
    b=(n+capacity-1)//capacity
    w=(n*u+400_000_000*b+999_999_999)//1_000_000_000
    return b,w,10*n+7+5*b+w+233*int(b>8)

def determines(rows,i,j):
    return all(a[i]!=b[i] or a[j]==b[j] for a,b in product(rows,repeat=2))

def component(rows):
    seen={rows[0]}
    while True:
        more={r for r in rows if any(a[0]==r[0] or a[1]==r[1] for a in seen)}
        if more==seen:
            return more
        seen=more

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for n in (119,120,122):
        Q=[quote(n,g) for g in range(130,180)]
        D=[(b,w,p<=1530) for b,w,p in Q]
        print(n,'copies. Boxes decide, kg decide, kg determine boxes, boxes determine kg:',
              determines(D,0,2),determines(D,1,2),determines(D,1,0),determines(D,0,1))
        assert determines(D,0,2) and determines(D,1,2)==(n!=119)
        assert determines(D,1,0)==(n==120) and not determines(D,0,1)
        if n==122:
            good={a for a in D if a[2]}
            assert all(t==(b<=8)==(w<=92) for b,w,t in D)
            assert component(D)==good and component(D[::-1])==set(D)-good
            assert sum(t for b,w,t in D)==35
            assert Q[12][:2]==(7,82) and Q[13][:2]==(8,82)
            for b in sorted({r[0] for r in D}):
                print('boxes',b,'billable kg',sorted({w for a,w,_ in D if a==b}))
            for g in (142,143,164,165):
                print(n,g,quote(n,g))
    print('PASS')
