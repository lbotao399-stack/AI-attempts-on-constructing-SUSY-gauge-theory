// Exact product/ordering replay on an irreducible noncommuting rotation subgroup.
// The theorem uses continuous compact Haar, not this finite fixture.
const p=1009, m=x=>((x%p)+p)%p, pw=(a,n)=>n?n%2?m(a*pw(m(a*a),(n-1)/2)):pw(m(a*a),n/2):1;
const iv=a=>pw(m(a),p-2), eq=(a,b)=>m(a-b)===0;
const G=[];
for(let rot=0;rot<3;rot++)for(let x of [1,-1])for(let y of [1,-1]){
 const s=[x,y,x*y];G.push(Array.from({length:9},(_,k)=>{const i=Math.floor(k/3),j=k%3;return j===(i+rot)%3?s[i]:0}));
}
const ix=a=>G.findIndex(g=>g.every((x,k)=>x===a[k]));
const prod=G.map(a=>G.map(b=>ix(Array.from({length:9},(_,k)=>{const i=(k/3)|0,j=k%3;return [0,1,2].reduce((s,l)=>s+a[3*i+l]*b[3*l+j],0)}))));
const n=G.length, I=G.findIndex(a=>a[0]===1&&a[4]===1&&a[8]===1);
const D=i=>G.map((_,j)=>Number(i===j));const H=G.map(()=>iv(n));
const add=(a,b)=>a.map((x,i)=>m(x+b[i])), scale=(a,c)=>a.map(x=>m(c*x));
const star=(a,b)=>{const o=G.map(()=>0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)o[prod[i][j]]=m(o[prod[i][j]]+a[i]*b[j]);return o;};
function mass(a){return m(a.reduce((s,x)=>s+x,0));}
let count=0;function chk(b){if(!b)throw Error("exact replay");count++;}
for(let k=0;k<9;k++)chk(eq(G.reduce((s,g)=>s+g[k],0),0));
for(let f=1;f<=48;f++)for(let l=1;l<=12;l++){
 let P=D(I),Q=D(I),coef=1;
 for(let j=0;j<l;j++){
  const ell=m(13+j+3*f), ee=m(1-ell);
  const raw=G.map((_,i)=>1+((i+1)*(j+2)*(f+1)+i*i)%29);
  const q=scale(raw,iv(mass(raw))), d=D((j*j+7*f)%n);
  P=star(star(P,d),add(scale(H,ell),scale(q,ee)));
  Q=star(star(Q,d),q);coef=m(coef*ee);
  const rhs=add(scale(H,1-coef),scale(Q,coef));
  for(let h=0;h<n;h++)chk(eq(P[h],rhs[h]));
  chk(eq(mass(P),1));chk(eq(mass(Q),1));
 }
 // Place separately fixed factors before and after actual opposite root.
 let b=0,a=0;const func=h=>m(7+f*h+h*h*h);
 for(let o=0;o<n;o++)for(let j=0;j<n;j++){
  const h=prod[(f+3)%n][prod[o][prod[(f+2)%n][j]]];
  const opposite=m(H[o]*G[o][f%9]);
  a=m(a+opposite*P[j]*func(h));b=m(b+opposite*Q[j]*func(h));
 }
 chk(eq(a,coef*b));
}
console.log(count+" exact ordered Haar-minorization and signed-reset checks passed.");
