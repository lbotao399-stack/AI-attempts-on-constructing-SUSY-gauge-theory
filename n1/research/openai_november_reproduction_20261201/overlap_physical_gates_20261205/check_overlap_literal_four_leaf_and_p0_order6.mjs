let checks=0;
const z=(r=0n,i=0n)=>[r,i],za=(a,b)=>z(a[0]+b[0],a[1]+b[1]),zn=a=>z(-a[0],-a[1]),zm=(a,b)=>z(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]);
const I=[[z(1n),z()],[z(),z(1n)]],g4=[[z(1n),z()],[z(),z(-1n)]],gj=[[z(),z(1n)],[z(1n),z()]], C=[[z(),z(0n,-1n)],[z(0n,1n),z()]];
const A=(a,b)=>a.map((r,j)=>r.map((v,k)=>za(v,b[j][k]))),sc=(a,b)=>a.map(r=>r.map(x=>zm(x,b))),mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>za(s,zm(x,b[k][j])),z())));
const eq=(a,b)=>a.every((r,j)=>r.every((v,k)=>v[0]===b[j][k][0]&&v[1]===b[j][k][1]));
for(let n=1n;n<=17n;n++)for(let m=1n;m<=19n;m++){
const r=m*m+n*n,c=m*m-n*n,s=2n*m*n,u=r-c;
const Ap=A(sc(I,z(-c)),sc(g4,z(0n,s))),H=mm(C,Ap), B=mm(C,sc(gj,z(0n,1n)));
if(!eq(mm(H,B),sc(mm(B,H),z(-1n))))throw Error("marked sign intertwinement");
const G=A(sc(I,z(u)),sc(g4,z(0n,-s))),Dt=A(sc(I,z(r*r)),sc(mm(Ap,Ap),z(-1n)));
if(!eq(mm(mm(G,Dt),G),sc(A(G,sc(I,z(-u))),z(4n*u*r*r))))throw Error("G second derivative");
checks++;
}
function qmul(a,b){let [w,x,y,z]=a,[W,X,Y,Z]=b;return [w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W]}
const qi=a=>[a[0],-a[1],-a[2],-a[3]];
function cm(a,b){return [a,b,qi(a),qi(b)].reduce(qmul)}
for(let x=-9;x<=9;x++)for(let y=-9;y<=9;y++)for(let z=-9;z<=9;z++){
const a=[3,x,y,z],b=[4,z+2,x-1,y+1],u=qi(a),v=qi(b);
const want=[a[2]*b[3]-a[3]*b[2],a[3]*b[1]-a[1]*b[3],a[1]*b[2]-a[2]*b[1]].map(t=>8*a[0]*b[0]*t);
const L=[cm(a,b),cm(b,u),cm(u,v),cm(v,a)];
if(want.some((v,j)=>v!==L.reduce((t,x)=>t+x[j+1],0)))throw Error("four leaves");
checks++;
}
console.log(checks+" exact quaternion and Gaussian-integer identities");
