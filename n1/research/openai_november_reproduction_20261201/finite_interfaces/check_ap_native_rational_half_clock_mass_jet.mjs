// Independent exact scalar AP recurrence and its physical mass derivative.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;};
const f=(n,d=1)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error('zero');if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];};
const add=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]),div=(x,y)=>f(x[0]*y[1],x[1]*y[0]),sc=(x,n)=>mul(x,f(n)),one=f(1),two=f(2),zero=f(0);
let checks=0;function ok(x){if(!x)throw Error('AP recurrence');checks++}const eq=(x,y)=>ok(x[0]===y[0]&&x[1]===y[1]);
function solve(N,w,s2){
 const R=N/2,D=add(mul(w,w),add(one,s2)),Dp=sc(w,2),theta=div(add(mul(sub(w,one),sub(w,one)),s2),w),thetaP=sub(one,div(add(one,s2),mul(w,w)));
 const a=add(two,theta), d=[a],dp=[thetaP],b=[div(one,w)],bp=[neg(div(one,mul(w,w)))];
 for(let j=1;j<R;j++){
  let c=j===1?2:1;
  d.push(sub(a,div(f(c),d[j-1])));
  dp.push(add(thetaP,div(sc(dp[j-1],c),mul(d[j-1],d[j-1]))));
  b.push(div(b[j-1],d[j-1]));
  bp.push(div(sub(bp[j-1],mul(b[j],dp[j-1])),d[j-1]));
  ok(sub(d[j],one)[0]>=0n);
 }
 const x=Array(R).fill(zero),xp=Array(R).fill(zero);
 for(let j=R-1;j>=0;j--){
  const u= j===0?2:1;
  x[j]=div(add(b[j],sc(x[j+1]??zero,u)),d[j]);
  xp[j]=div(sub(add(bp[j],sc(xp[j+1]??zero,u)),mul(dp[j],x[j])),d[j]);
 }
 const ext=(x,t)=>{if(t<0)return ext(x,-t);if(t>=N)return neg(ext(x,t-N));if(t===R)return zero;return t<R?x[t]:neg(x[N-t]);};
 for(let t=0;t<N;t++){
  const y=ext(x,t),a=add(ext(x,t-1),ext(x,t+1));
  eq(sub(mul(D,y),mul(w,a)),t===0?one:zero);
  eq(add(sub(mul(Dp,y),a),sub(mul(D,ext(xp,t)),mul(w,add(ext(xp,t-1),ext(xp,t+1))))),zero);
 }
 if(w[0]===w[1]&&!s2[0])for(let t=0;t<R;t++){eq(x[t],f(R-t,2));eq(xp[t],neg(x[t]));}
}
for(const N of [4,6,12,36,48])for(const w of [f(1),f(339,340),f(341,340),f(13,10),f(1,2),f(7)])for(const s of [f(0),f(1,100),f(3,7)])solve(N,w,s);
console.log({exactChecks:checks});