const R=(a,b=1n)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d], neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>[a*c,b*d], div=([a,b],[c,d])=>[a*d,b*c], cmp=([a,b],[c,d])=>a*d-b*c, sq=a=>mul(a,a), pow=([a,b],n)=>[a**BigInt(n),b**BigInt(n)];
const cosh=(r,n)=>div(add(pow(r,n),[pow(r,n)[1],pow(r,n)[0]]),R(2));
let checks=0;
for(let i=1;i<257;i++){
 const r=R(17+i%19,11+i%7), x=sub(cosh(r,2),R(1));
 const g=[cosh(r,0),cosh(r,2),cosh(r,4)], o=[cosh(r,1),cosh(r,3),cosh(r,5)];
 for(const [want,have] of [[x,sub(g[1],g[0])],[sq(x),div(add(sub(g[2],mul(R(4),g[1])),R(3)),R(2))],[x,div(sub(o[1],o[0]),mul(R(2),o[0]))],[sq(x),div(add(sub(o[2],mul(R(3),o[1])),mul(R(2),o[0])),mul(R(4),o[0]))]]){
  if(cmp(want,have)!==0n)throw Error("parity moment"); checks++;
 }
 const values=Array.from({length:5},(_,j)=>R((i*13+j*17)%91,13)), weights=values.map((_,j)=>R(1+(i*5+j*7)%29)), u=R(1+i%27,5), a=R(i%19-20,9);
 let m0=R(0), m1=R(0), m2=R(0), mass=R(0);
 for(let j=0;j<values.length;j++){const x=values[j],w=weights[j];m0=add(m0,w);m1=add(m1,mul(w,x));m2=add(m2,mul(w,sq(x)));if(cmp(x,u)>=0n)mass=add(mass,w)}
 if(cmp(mass,div(m1,u))>0n||cmp(mass,div(add(sub(m2,mul(mul(R(2),a),m1)),mul(sq(a),m0)),sq(sub(u,a))))>0n)throw Error("majorant"); checks+=2;
}
console.log(checks+" exact odd/even moments and tail bounds passed");
