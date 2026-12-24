"""Comprobador exacto (fractions) de los certificados. Uso: python -I -B verifica.py cert.txt [...]"""
import sys
if not __debug__: sys.exit("no ejecutar con -O: las comprobaciones usan assert")
from fractions import Fraction as Fr
J=[1,2,4,6,5,3]                      # aristas A=1,B=2,C=4 que NO contienen la celda: PA,PB,PC,SA,SB,SC
CONF=[(i,j) for i in range(6) for j in range(i,6) if J[i]&J[j]==0]
def celdas(v): g,a,b=v; return [a,b,g,1-b-g,1-a-g,1-a-b]
def lee(txt):
    L=txt.split('\n')
    def cab(i,nombre,k):
        z=L[i].split(); assert z[0]==nombre and len(z)==k+1,"cabecera"; return [int(x) for x in z[1:]]
    r,=cab(0,'r',1); c=Fr(*cab(1,'c',2)); den,=cab(2,'den',1); assert den==10**7; n,=cab(3,'planes',1); assert n>=1; P=[]
    for i in range(n):
        F=[]
        for part in L[4+i].split(';'):
            z=list(map(int,part.split())); assert z[0]==len(z)-1; F.append(z[1:])
        assert len(F)==6; P.append(F)
    na,=cab(4+n,'arbol',1); T=[x.split() for x in L[5+n:5+n+na]]; assert len(T)==na and not ''.join(L[5+n+na:]).strip()
    return r,c,den,P,T
def verifica(txt):
    r,c,den,P,T=lee(txt); m=r-3; assert m>=1 and Fr(1,2)<=c<1
    for F in P:                       # tipos validos y familias cruzadas-intersecantes
        for fam in F:
            assert fam and len(set(fam))==len(fam) and all(0<t<(1<<m) for t in fam)
        for i,j in CONF: assert all(x&y for x in F[i] for y in F[j]),"no intersecante"
    s=1-c; u=(2-c)/2; h=Fr(1,2); z=Fr(0); O=(z,z,z)
    R=[(O,(s,z,z),(s,h,z),(s,h,h)),(O,(z,u,z),(z,u,1-u),(s,h,h)),(O,(z,u,z),(s,h,z),(s,h,h)),(O,(z,u,1-u),(z,h,h),(s,h,h))]
    pos=0; hojas=0; usados=set()
    def rec(tet):
        nonlocal pos,hojas
        t=T[pos]; pos+=1
        if t[0]=='S':
            assert len(t)==3
            i,j=int(t[1]),int(t[2]); assert 0<=i<4 and 0<=j<4 and i!=j
            M=tuple((x+y)/2 for x,y in zip(tet[i],tet[j]))
            rec(tuple(M if k==j else tet[k] for k in range(4))); rec(tuple(M if k==i else tet[k] for k in range(4)))
        else:
            assert t[0]=='L' and 0<=int(t[1])<len(P); F=P[int(t[1])]; usados.add(int(t[1])); w=list(map(int,t[2:])); n=sum(map(len,F)); assert len(w)==4*n and min(w)>=0
            for q in range(4):
                sz=celdas(tet[q]); assert min(sz)>=0; ww=w[q*n:(q+1)*n]; k=0; carga=[0]*m
                for ce in range(6):
                    tot=0
                    for ty in F[ce]:
                        tot+=ww[k]
                        for i in range(m):
                            if ty>>i&1: carga[i]+=ww[k]
                        k+=1
                    assert Fr(tot,den)>=sz[ce],"masa insuficiente"
                assert max(Fr(x,den) for x in carga)<=c,"carga excesiva"
            hojas+=1
    for t in R: rec(t)
    assert pos==len(T)
    K=max(sum(1 for fam in P[p] for ty in fam if ty>>i&1) for p in usados for i in range(m))-1
    return r,c,hojas,len(usados),max(K,1)
if __name__=="__main__":
    for f in sys.argv[1:]:
        txt=open(f).read(); r,c,h,p,K=verifica(txt); print(f"OK r={r} c={c}={float(c):.5f} hojas={h} planes={p} K={K}: f(k,{r}) <= ceil({c}*k)+{K}")
        # controles negativos
        L=txt.rstrip('\n').split('\n'); malos=0
        L1=L[:]; a=L1[1].split(); L1[1]=f"c {int(a[1])*50-1} {int(a[2])*50}"          # c menor
        n=int(L[3].split()[1]); iL=next(i for i in range(5+n,len(L)) if L[i][0]=='L')
        q=L[iL].split(); idx=max(range(2,len(q)),key=lambda i:int(q[i])); q2=q[:]; q2[idx]=str(int(q[idx])//2); L2=L[:]; L2[iL]=' '.join(q2)   # masa rebajada
        L3=L[:iL]+L[iL+1:]; L3[4+n]=f"arbol {int(L[4+n].split()[1])-1}"                  # hoja borrada
        pid=int(q[1]); fam=[list(map(int,x.split())) for x in L[4+pid].split(';')]; fam[0]=[len(fam[0])]+[1]*0+fam[0][1:]; fam[0][1]=1; L4=L[:]; L4[4+pid]=' ; '.join(' '.join(map(str,x)) for x in fam) # tipo cambiado
        L5=L[:]; q5=q[:]; q5[1]=str(pid-n); L5[iL]=' '.join(q5)                          # indice negativo
        iS=next(i for i in range(5+n,len(L)) if L[i][0]=='S'); L6=L[:]; L6[iS]+=' 0'     # argumento sobrante
        for X in (L1,L2,L3,L4,L5,L6):
            try: verifica('\n'.join(X)+'\n')
            except (AssertionError,IndexError,ValueError): malos+=1
        print(f"   controles negativos rechazados: {malos}/6")
