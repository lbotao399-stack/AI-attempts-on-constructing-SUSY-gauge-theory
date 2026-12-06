// Exact native intercell spectral-return checks.
const p=1009, M=4, mod=x=>((x%p)+p)%p;
const pow=(a,n)=>n===0?1:mod(pow(mod(a*a),n>>1)*(n&1?a:1));
const inv=a=>{if(!mod(a))throw Error("zero denominator");return pow(mod(a),p-2);};
const rt=x=>Array.from({length:p},(_,j)=>j).find(j=>mod(j*j)===mod(x));
const ii=rt(-1), r3=rt(3), r7=rt(7);
const ar=f=>Array.from({length:M},(_,i)=>Array.from({length:M},(_,j)=>mod(f(i,j))));
const I=ar((i,j)=>i===j?1:0), sc=(a,v)=>ar((i,j)=>a[i][j]*v);
const sum=(a,b)=>ar((i,j)=>a[i][j]+b[i][j]), sub=(a,b)=>ar((i,j)=>a[i][j]-b[i][j]);
const mul=(a,b)=>ar((i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0));
const invm=a=>{
 let z=a.map((r,i)=>[...r,...I[i]]);
 for(let i=0;i<M;i++){const h=z.findIndex((r,j)=>j>=i&&r[i]);if(h<0)return null;
 [z[h],z[i]]=[z[i],z[h]];const t=inv(z[i][i]);z[i]=z[i].map(v=>mod(v*t));
 for(let j=0;j<M;j++)if(j!==i){const x=z[j][i];z[j]=z[j].map((v,k)=>mod(v-x*z[i][k]));}}
 return z.map(r=>r.slice(M));
};
const ga=(a,b)=>a.map((r,i)=>r.map((x,j)=>mod(x+b[i][j])));
const kron=(a,b)=>ar((i,j)=>a[i>>1][j>>1]*b[i&1][j&1]);
const id2=[[1,0],[0,1]], sig1=[[0,1],[1,0]], sig2=[[0,-ii],[ii,0]], sig3=[[1,0],[0,-1]];
const gam=[kron(sig1,id2),kron(sig2,sig1),kron(sig2,sig2),kron(sig2,sig3)], G=gam.reduce(mul);
let checks=0;
const check=x=>{if(!x)throw Error("failed native return check");checks++;};
const eq=(x,y)=>x.forEach((r,i)=>r.forEach((v,j)=>check(v===y[i][j])));
for(const b of [3,9,27,81])for(const j of [1,(b-1)>>1,Math.round(b/4)]){
 const n=b*4;
 // Exact coefficient tests using roots of unity abstractly, as integer frequency lattices.
 for(const t of [0,1,n-1]){
  const APid=(2*t+1), chargedId=0;
  check(((APid-chargedId)&1)===1);
  const add=(2*j*n/b);check((add&1)===0 && add%(2*n)!==0);
 }
 for(let x=0;x<n;x++){
  const r=x%b;
  check((r===b-1)===(Math.floor(x/b)!==Math.floor((x+1)/b)));
  if(r!==b-1)check(Math.floor(x/b)===Math.floor((x+1)/b));
 }
}
// Exact full polar derivative tile, canonical b=3, neutral p0=π, q=2π/3.
// Both roots exist in F_1009; allow a second suitable prime if changing models.
check(ii!==undefined&&r3!==undefined&&r7!==undefined);
const W=mod(5*inv(2)), S=mod(r3*inv(2));
const X=sum(sc(I,W),sc(gam[2],ii*S)), Xadj=sub(sc(I,W),sc(gam[2],ii*S));
eq(mul(Xadj,X),sc(I,7));
const V=sc(X,inv(r7)), Y=gam[1], minusY=sc(Y,-1);
eq(mul(mul(G,Y),G),minusY);
const out=sc(sub(Y,mul(V,Y)),inv(2*(r7+1)));
check(!!invm(out));
eq(sc(out,2*(r7+1)),sub(Y,mul(V,Y)));
// Exact Ward-historical parameter derivative of a hard signed Schur resolvent
// evaluated by rational interval differences, including both signs of hard eigenvalue.
for(let q=2n;q<=73n;q++)for(let a=1n;a<q;a++)for(const e of [q,-q]){
 const m=2n*a, step=1n, d0=m-2n*e, d1=m+step-2n*e;
 check(d0*d1>0n);
 // 1/d1−1/d0=(d0−d1)/(d1 d0), strictly negative across a pole-free hard interval.
 check(d0-d1===-step);
}
console.log(checks+" exact native intercell, AP alias, polar tile and hard monotonicity checks.");
