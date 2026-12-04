import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return[a/g,b/g];};
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const sub=(x,[a,b])=>plus(x,[-a,b]);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const pow=([a,b],j)=>Q(a**BigInt(j),b**BigInt(j));
const one=Q(1),two=Q(2),half=Q(1,2);
const lt=([a,b],[c,d])=>a*d<c*b;
const le=(x,y)=>!lt(y,x);
const avg=(x,y)=>mul(half,plus(x,y));
const kernel=(N,k,r)=>div(plus(pow(r,k),pow(r,N-k)),plus(one,pow(r,N)));
let checks=0;
for(let N=9;N<=34;N++)for(let d=1;2*d<Math.floor(N/2);d++)for(let p=1;p<=8;p++){
const r=Q(p,8),n=Math.floor(N/2),rn=pow(r,d),x=avg(rn,div(one,rn));
const mm=[0,1,2].map(m=>N%2?avg(kernel(N,n-m*d,r),kernel(N,n+1-m*d,r)):kernel(N,n-m*d,r));
assert.deepEqual(mm[1],mul(mm[0],x));assert.deepEqual(mm[2],mul(mm[0],sub(mul(two,mul(x,x)),one)));checks+=2;
for(const [l,u] of [[Q(9,8),Q(7,4)],[Q(5,4),Q(2)],[Q(2),Q(3)]]){
const pol=mul(sub(x,l),sub(u,x)),width=sub(u,l),cap=mul(Q(1,4),mul(width,width));
const z=sub(sub(mul(plus(l,u),mm[1]),mul(plus(mul(l,u),half),mm[0])),mul(half,mm[2]));
assert.deepEqual(z,mul(pol,mm[0]));checks++;
assert(le(pol,(lt(l,x)&&lt(x,u))?cap:Q(0)));checks++;
assert(le(mm[0],one));checks++;
}
}
const val=(x)=>mul(sub(x,Q(2)),sub(Q(4),x));
assert.deepEqual(val(Q(3)),one);assert.deepEqual(val(one),Q(-3));assert(lt(plus(val(Q(3)),val(one)),Q(0)));checks+=3;
console.log(checks+" exact band-clock checks");
