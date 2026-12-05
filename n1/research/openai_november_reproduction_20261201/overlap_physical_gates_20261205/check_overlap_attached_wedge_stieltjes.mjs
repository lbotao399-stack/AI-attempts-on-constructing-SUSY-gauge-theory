// Exact finite-field layer cake with atomic spectral data and distinct skew pairs.
const p=1009,M=x=>((x%p)+p)%p;
const pow=(x,n)=>{let y=1;while(n){if(n%2)y=M(y*x);x=M(x*x);n=Math.floor(n/2)}return y};
const inv=x=>pow(M(x),p-2);
const cut=31;let seed=13,n=0;
const r=()=>{seed=48271*seed%2147483647;return seed%p};
const ok=b=>{if(!b)throw Error("Stieltjes identity");n++};
for(let it=0;it<500;it++){
 const xs=Array.from({length:5},()=>1+r()%cut),ys=xs.slice();
 const atom=xs.map((_,i)=>ys.map((_,j)=>i===j?0:r()));
 const Mxy=(x,y)=>xs.reduce((s,u,i)=>s+ys.reduce((t,v,j)=>t+(u<=x&&v<=y?atom[i][j]:0),0),0);
 const I=(a,b)=>M(inv(a)-inv(b));
 const sx=[...new Set([...xs,cut])].sort((a,b)=>a-b),sy=[...new Set([...ys,cut])].sort((a,b)=>a-b);
 let D=0;for(let i=0;i<xs.length;i++)for(let j=0;j<ys.length;j++)D=M(D+M(atom[i][j]*inv(xs[i]))*inv(ys[j]));
 let B=M(M(Mxy(cut,cut)*inv(cut))*inv(cut));
 for(let i=0;i<sx.length-1;i++)B=M(B+M(Mxy(sx[i],cut)*I(sx[i],sx[i+1]))*inv(cut));
 for(let j=0;j<sy.length-1;j++)B=M(B+M(Mxy(cut,sy[j])*I(sy[j],sy[j+1]))*inv(cut));
 for(let i=0;i<sx.length-1;i++)for(let j=0;j<sy.length-1;j++)B=M(B+M(Mxy(sx[i],sy[j])*I(sx[i],sx[i+1]))*I(sy[j],sy[j+1]));
 ok(B===D);
 const single=r();const ns=1+r()%cut;
 ok(M(single*inv(ns))===M(single*inv(cut)+single*I(ns,cut)));
}
console.log(n+" exact Stieltjes checks");