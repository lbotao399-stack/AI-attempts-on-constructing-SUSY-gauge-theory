const Q=(a,b=1)=>[BigInt(a),BigInt(b)], add=([a,b],[c,d])=>[a*d+b*c,b*d], neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>[a*c,b*d], inv=([a,b])=>a<0n?[-b,-a]:[b,a], div=(a,b)=>mul(a,inv(b)), cmp=([a,b],[c,d])=>a*d-b*c, pow=(a,n)=>n<0?pow(inv(a),-n):[a[0]**BigInt(n),a[1]**BigInt(n)], sq=a=>pow(a,2), scale=(a,n)=>mul(a,Q(n)), cs=(r,n)=>div(add(pow(r,n),pow(r,-n)),Q(2));
let comparisons=0; const chk=(left,right,tag,ineq=false)=>{const v=cmp(left,right); if(ineq?v<0n:v!==0n)throw Error(tag);comparisons++;};
const one=Q(1),two=Q(2),oneHalf=Q(1,2);
for(let i=1;i<=12000;i++){
 const x=Q(26+i%79,17+i%9), u=Q(1+i%48,52+i%119);
 const X=sub(cs(x,2),one), X2=sq(X);
 for(const odd of [0,1]){
  const [g0,g1,g2]=[0,1,2].map(j=>mul(u,cs(x,2*j+odd)));
  const m1=odd?mul(sub(g1,g0),oneHalf):sub(g1,g0);
  const m2=odd?div(add(sub(g2,scale(g1,3)),scale(g0,2)),Q(4)):mul(add(sub(g2,scale(g1,4)),scale(g0,3)),oneHalf);
  chk(m1,mul(g0,X),"first moment");
  chk(m2,mul(g0,X2),"second moment");
  const filtered=odd?sub(g1,g0):scale(sub(g1,g0),2);
  chk(filtered,scale(mul(g0,X),2),"same-clock Euclidean filtered norm");
 }
 const q=i%17,y=Q(105+i%99,103+i%29), f=mul(u,cs(x,q)),W=scale(X,2);
 chk(mul(f,W),sub(add(mul(u,cs(x,q+2)),mul(u,cs(x,q-2))),scale(f,2)),"shifted Euclidean filter");
 const C=div(sub(one,sq(y)),add(one,sq(y))),T=div(scale(y,2),add(one,sq(y)));
 chk(add(sq(C),sq(T)),one,"unitary phase");
 chk(sq(scale(T,2)),scale(sub(one,sub(sq(C),sq(T))),2),"real-time multiplier");
 const smaller=Q(41+i%12,32+i%8),larger=add(smaller,Q(1,18)),w0=cs(smaller,1),w1=cs(larger,1);
 chk(w1,w0,"odd band baseline unweighting",true);
 chk(mul(two,cs(x,2)),pow(x,2),"exp moment",true);
}
console.log(comparisons+" exact rational physical-unit clock and filter comparisons");
