import assert from "node:assert/strict";
const p=1009,mod=x=>((x%p)+p)%p;
function pow(x,k){let y=1;while(k){if(k%2)y=mod(y*x);x=mod(x*x);k=Math.floor(k/2);}return y;}
function inv(x){assert.notEqual(mod(x),0);return pow(mod(x),p-2);}
const I=[1,0,0,0], QI=[0,1,0,0],QJ=[0,0,1,0],QK=[0,0,0,1], Id=I.slice(1).map((_,a)=>I.slice(1).map((_,b)=>+(a===b)));
const cj=q=>[q[0],...q.slice(1).map(x=>mod(-x))];
function qm(u,v){const [a,b,c,d]=u,[e,f,g,h]=v;return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(mod)}
const adj=q=>[QI,QJ,QK].map((_,a)=>[QI,QJ,QK].map(v=>qm(qm(q,v),cj(q))[a+1]));
let tests=0;const ok=b=>{assert.ok(b);tests++};
const e=(a,b)=>{assert.equal(a,b);tests++};
const ne=(a,b)=>{assert.notEqual(a,b);tests++};
for(const u of [I,QI,QJ,QK])for(const v of [I,QI,QJ,QK]){
 const Au=adj(u),Av=adj(v);
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){
 e(Au[a][b],a===b?Au[a][a]:0);e(mod(Au[a][a]*Av[a][b]),mod(Av[a][b]*Au[b][b]));
 }
}
e(qm(qm(qm(QI,QJ),cj(QI)),cj(QJ))[0],p-1);
function dense(m){const n=m.length; const a=m.map((row,i)=>row.concat(row.map((_,j)=>+(i===j))));
 for(let j=0;j<n;j++){let k=j;while(k<n&&a[k][j]===0)k++;assert.ok(k<n);[a[j],a[k]]=[a[k],a[j]];
 const di=inv(a[j][j]);for(let l=j;l<2*n;l++)a[j][l]=mod(a[j][l]*di);
 for(let i=0;i<n;i++)if(i!==j&&a[i][j]){const z=a[i][j];for(let l=j;l<2*n;l++)a[i][l]=mod(a[i][l]-z*a[j][l]);}}
 return a.map(row=>row.slice(n));
}
// Native AP Wilson Wilson-diagonal mass, use full four spin entries and all colors.
// Two transverse periods are 1, both transverse links are identity (exact cancellation).
const T=4,X=3,spin=4,col=3,n=T*X*spin*col,half=inv(2);
const idx=(t,x,s,c)=>(((t*X+x)*spin+s)*col+c);
const gt=(a,b)=>+(a===(b^2)),gx=(a,b)=>a===b?(a<2?1:-1):0;
function setup(u,v){
 const Q=(t,x)=>(t===1||t===2)?(x===0?u:x===1?v:I):I;
 const D=Array.from({length:n},()=>Array(n).fill(0));
 const set=(a,b,z)=>{D[a][b]=mod(D[a][b]+z)};
 for(let t=0;t<T;t++)for(let x=0;x<X;x++)for(let a=0;a<spin;a++)for(let c=0;c<col;c++){
  const z=idx(t,x,a,c);set(z,z,2);
  for(const f of [-1,1]){
   const ts=(t+f+T)%T,xs=(x+f+X)%X;
   const A=adj(f===1?Q(t,x):cj(Q(t,xs)));
   const seam=t+f<0||t+f>=T?-1:1;
   for(let b=0;b<spin;b++){
    set(z,idx(ts,x,b,c),-half*(+(a===b)-f*gt(a,b))*seam);
    for(let ca=0;ca<col;ca++)set(z,idx(t,xs,b,ca),-half*(+(a===b)-f*gx(a,b))*A[c][ca]);
   }
  }
 }
 return dense(D);
}
const gd=setup(QI,QJ);
const get=(G,t,x,c,d,a,b)=>G[idx(t,x,a,c)][idx(t,x,b,d)];
for(const [t,x] of [[0,0],[3,0],[0,1],[3,1]])for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++) if(c!==d)e(get(gd,t,x,c,d,a,b),0);
function til(t){const B=inv(1+t*t);return [0,mod((1-t*t)*B),mod(2*t*B),0];}
const plus=til(2),minus=til(-2),A=adj(plus),B=adj(QJ);
ok(A.some((r,i)=>r.some((_,j)=>mod(r.reduce((z,x,k)=>z+x*B[k][j],0)-B[i].reduce((z,x,k)=>z+x*A[k][j],0))!==0)));
const gp=setup(plus,QJ),gm=setup(minus,QJ);
// D2 conjugation maps the perturbation t→−t and gives exact odd/even entries.
let broken=0;
for(const [t,x] of [[0,0],[3,0],[0,1],[3,1]])for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
 const signs=[1,-1,-1],val=get(gp,t,x,c,d,a,b);
 e(get(gm,t,x,c,d,a,b),mod(val*signs[c]*signs[d]));
 if(c!==d&&val!==0)broken++;
}
ne(broken,0);
console.log({tests,broken});
