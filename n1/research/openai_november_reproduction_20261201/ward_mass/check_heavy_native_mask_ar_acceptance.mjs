
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const r=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero divisor');const z=gcd(a,b)*(b<0n?-1n:1n);return [a/z,b/z]};
const A=([a,b],[c,d])=>r(a*d+b*c,b*d), M=([a,b],[c,d])=>r(a*c,b*d), S=(a,[c,d])=>A(a,[-c,d]), D=(a,[c,d])=>M(a,r(d,c));
const I=(n)=>r(n), Z=I(0), O=I(1), R=(a,k)=>M(a,I(k)), eq=([a,b],[c,d])=>a===c&&b===d;
const pow=([a,b],n)=>r(a**BigInt(n),b**BigInt(n)), T=(d,s)=>r(s?7:1, (s?8n:1n)*2n**BigInt(d-1)), ts=(d,s,n)=>pow(T(d,s),n);
const chi=(a,b,j)=>j>=Math.abs(a-b)+1&&j<=a+b-1&&(a+b+j)%2===1?1:0;
const marks=[[1,2],[2,3]], X=(i,u,v)=>marks[i].reduce((q,j)=>q+chi(u,v,j),0);
const pm=(u,w,mask)=>mask? r(2*(u===w)-chi(u,w,2),4):I(u===w?1:0);
let terms=0;
function slice(u,i,j,a,b,mask,grade=false){
 let c=Z;
 for(let s=0;s<2;s++)
 for(let w=Math.max(1,u-1);w<=u+1;w++)
 for(let v=Math.max(1,u-3);v<=u+3;v++){
  const p=X(i,w,v)*X(j,u,v)*(grade&&s?-1:1);
  const q=pm(u,w,mask);
  if(!p||!q[0])continue;
  const h=M(M(ts(u,s,a/2+1),ts(w,s,a/2+1)),ts(v,1-s,b+2));
  c=A(c,R(M(h,q),p));terms++;
 }
 return c;
}
const tail=(n)=>D(O,S(O,r(1,2n**BigInt(n))));
const part=(n,graded=false)=> M(A(O,R(pow(r(7,8),n),graded?-1:1)),tail(n));
const evalM=(a,b,mask,grade=false)=>{
 const N=a+b+4;
 return marks.map((_,i)=>marks.map((_,j)=>{
  let tot=Z;
  for(let u=1;u<=5;u++)tot=A(tot,slice(u,i,j,a,b,mask,grade));
  for(let u=6;u<11;u++)if(!eq(slice(u+1,i,j,a,b,mask,grade),M(slice(u,i,j,a,b,mask,grade),r(1,2n**BigInt(N)))))throw Error("tail translation");
  return D(A(tot,M(slice(6,i,j,a,b,mask,grade),tail(N))),part(36));
 }));
};
const mat=(a,b,f)=>a.map((u,i)=>u.map((x,j)=>f(x,b[i][j])));
const det=a=>S(M(a[0][0],a[1][1]),M(a[0][1],a[1][0])), psd=a=>eq(a[0][1],a[1][0])&&a[0][0][0]>=0n&&a[1][1][0]>=0n&&det(a)[0]>=0n;
const G=evalM(22,10,false), J=evalM(22,10,true), B=evalM(24,10,false), P=evalM(24,10,true);
const dGB=mat(G,B,S), young=mat(P,dGB,(x,y)=>R(A(x,y),2)), graded=evalM(24,10,true,true);
for(const H of [G,J,B,P,mat(G,J,S),dGB,mat(B,P,S),mat(young,J,S)])if(!psd(H))throw Error("native Loewner check");
if(eq(graded[0][0],P[0][0])||part(38,true)[0]<=0n||eq(part(38),part(38,true)))throw Error("lost AP vs auxiliary graded distinction");
for(let i=1;i<=25;i++)for(let j=1;j<=25;j++){
 const p=(n,j)=>chi(i,j,n);
 if(p(1,j)!==(i===j?1:0)||p(2,j)!==(Math.abs(i-j)===1?1:0))throw Error("character/fusion");
}
const units=x=> Number(x[0])/Number(x[1]), output=a=>a.map(u=>u.map(units));
console.log({terms,G:output(G),J:output(J),B:output(B),D:output(P),partitionRatio:units(D(part(38),part(36))),markedAP:units(P[0][0]),wrongGrade:units(graded[0][0]),areaLoss:units(S(det(G),det(mat(G,J,S))))});
