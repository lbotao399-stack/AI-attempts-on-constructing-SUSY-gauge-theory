// Exact integer/rational fixtures for the null-saturation algebra.
const det=a=>a.length===0?1n:a.length===1?a[0][0]:a[0].reduce((s,x,j)=>s+(j%2?-1n:1n)*x*det(a.slice(1).map(r=>r.filter((_,k)=>j!==k))),0n);
const tr=a=>a.reduce((s,r,j)=>s+r[j],0n);
const T=a=>a[0].map((_,i)=>a.map(r=>r[i]));
const mul=(a,b)=>a.map(r=>T(b).map(t=>r.reduce((s,x,i)=>s+x*t[i],0n)));
const plus=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]));
const E=a=>(tr(a)**2n-tr(mul(a,a)))/2n;
const ok=(x,n)=>{if(!x)throw Error(n);};let cases=0;
for(let w1=1;w1<=6;w1++)for(let w2=1;w2<=6;w2++)for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
  const w=BigInt(w1),z=BigInt(w2),p=w*z;
  const u=[[BigInt(a),BigInt(b)],[BigInt(c),BigInt(d)]];
  const x=mul(mul(u,[[z,0n],[0n,w]]),T(u)); // X multiplied by p
  const y=mul(T(u),u).map(r=>r.map(v=>v*p));
  ok(E(x)===p*det(mul(T(u),u)),"full two-null saturation");
  const mixed=tr(x)*tr(y)-tr(mul(x,y));
  ok(E(plus(x,y))===E(x)+mixed+E(y)&&mixed>=0n,"positive mixed coefficient");
  const k=tr(mul(T(u),u)); // norm(U)^2 <= trace(U*U)
  ok(tr(x)<=k*(w+z)&&E(x)<=p*k*k,"inverse elementary upper");
  cases+=3;
}
console.log(cases+" exact null-saturated, mixed and inverse-elementary checks");
