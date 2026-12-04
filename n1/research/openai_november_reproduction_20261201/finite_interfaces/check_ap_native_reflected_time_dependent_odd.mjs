import assert from 'node:assert/strict';
const z=(n)=>Array.from({length:n},()=>Array(n).fill(0n));
const I=(n)=>z(n).map((r,i)=>r.map((_,j)=>BigInt(i===j)));
const T=a=>a.map((r,i)=>r.map((_,j)=>a[j][i]));
const sm=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]));
const sc=(a,b)=>a.map(r=>r.map(x=>x*BigInt(b)));
const mm=(a,b)=>{const n=a.length,c=z(n);for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(a[i][k])for(let j=0;j<n;j++)if(b[k][j])c[i][j]+=a[i][k]*b[k][j];return c;};
const tk=(a,b)=>{const n=a.length,m=b.length,c=z(n*m);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(a[i][j])for(let k=0;k<m;k++)for(let l=0;l<m;l++)c[i*m+k][j*m+l]=a[i][j]*b[k][l];return c;};
const ip=(a,b)=>a.reduce((s,r,i)=>r.reduce((v,x,j)=>v+x*b[i][j],s),0n);
const n=8, id=I(n), X=[[0n,1n],[1n,0n]], Z=[[1n,0n],[0n,-1n]], ii=I(2);
const pr=[tk(tk(X,ii),ii),tk(tk(Z,X),ii),tk(tk(Z,Z),X)];
const parity=tk(tk(Z,Z),Z), e1=tk(tk(X,X),ii),e2=tk(tk(Z,ii),ii);
let checks=0,highContractions=0;const ok=x=>{assert(x);checks++};
for(let i=0;i<3;i++){
 ok(ip(mm(pr[i],pr[i]),id)===8n);
 ok(ip(sm(mm(pr[i],parity),mm(parity,pr[i])),sm(mm(pr[i],parity),mm(parity,pr[i])))===0n);
}
const contraction=(W,C)=>{const a=z(n);for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++)for(let l=0;l<n;l++)a[i][j]+=W[i*n+k][j*n+l]*C[k][l];return a;};
for(let a=2;a<=8;a++)for(let b=2;b<=8;b++){
 const B1=sm(sc(id,a),e1),B2=sm(sc(id,b),e2);
 const C1=sm(sc(id,b+1),e1),C2=sm(sc(id,a+1),e2);
 const B=mm(B2,B1),C=mm(C2,C1), D=ip(C,C);
 ok(ip(mm(B1,B2),B)!==ip(B,B)); // noncommuting actual order
 const scales=[BigInt(a),BigInt(b),BigInt(a+b)], cl=pr.map((m,j)=>sc(m,scales[j]));
 const cc=mm(mm(cl[0],cl[1]),cl[2]);
 const den=ip(B,B)*D;let compressed=z(n), req=sc(cc,D);
 for(let k=0;k<8;k++){
  let lo=id,hi=id,c=0;
  for(let j=0;j<3;j++)if((k>>j)&1){lo=mm(lo,parity);hi=mm(hi,pr[j]);c++}else lo=mm(lo,cl[j]);
  const high=mm(mm(C2,hi),C1), price=ip(high,C);
  if(c%2)ok(price===0n);
  if(c===2&&price!==0n){highContractions++; req=sm(req,sc(lo,price));ok(ip(cc,lo)===0n);}
  compressed=sm(compressed,sc(mm(mm(B2,lo),B1),price));
 }
 const same=mm(mm(B2,req),B1), diff=sm(same,sc(compressed,-1));ok(ip(diff,diff)===0n);
 const amp=ip(compressed,compressed), minprod=BigInt((a-1)*(b-1)),maxprod=BigInt((a+1)*(b+1));
 ok(amp*maxprod**2n>=D*den*minprod**2n*scales.reduce((r,x)=>r*x*x,1n));
 if(a===2||b===2){
  const p=cl.map((l,j)=>sm(tk(l,id),tk(parity,pr[j])));
  const native=mm(mm(tk(B2,C2),mm(mm(p[0],p[1]),p[2])),tk(B1,C1));
  const W=contraction(native,C), cmp=sm(W,sc(compressed,-1));
  ok(ip(cmp,cmp)===0n);
  ok(ip(native,native)*D>=amp);
 }
}
ok(highContractions>0);
console.log({checks,highContractions});
