const pow=(a,n)=>[a[0]**BigInt(n),a[1]**BigInt(n)],R=(a,b=1)=>[BigInt(a),BigInt(b)],add=([a,b],[c,d])=>[a*d+b*c,b*d],mul=([a,b],[c,d])=>[a*c,b*d],sub=(u,[c,d])=>add(u,[-c,d]), inv=([a,b])=>[b,a],sq=a=>mul(a,a),half=a=>mul(a,R(1,2)),cosh=(y,k)=>half(add(pow(y,k),inv(pow(y,k))));
const eq=([a,b],[c,d])=>a*d===b*c;
let count=0;
for(let j=1;j<=512;j++){
 const y=R(17+j%19,11+j%7), a=R((3*j)%91-45,16), x=sub(cosh(y,4),R(1));
 const e1calc=half(sq(sub(pow(y,2),inv(pow(y,2))))),e2calc=sq(sub(x,a));
 for(const parity of [0,1]){
  const g0=cosh(y,parity?2:0),g1=cosh(y,parity?6:4),g2=cosh(y,parity?10:8);
  const m1=mul(sub(g1,g0),parity?R(1,2):R(1)),m2=parity?mul(add(sub(g2,mul(R(3),g1)),mul(R(2),g0)),R(1,4)):half(add(sub(g2,mul(R(4),g1)),mul(R(3),g0)));
  if(!eq(mul(e1calc,g0),m1)||!eq(mul(e2calc,g0),add(sub(m2,mul(mul(R(2),a),m1)),mul(sq(a),g0))))throw Error("native clock identity");
  count+=2;
 }
}
console.log(count+' exact parity and norm-difference checks passed');
