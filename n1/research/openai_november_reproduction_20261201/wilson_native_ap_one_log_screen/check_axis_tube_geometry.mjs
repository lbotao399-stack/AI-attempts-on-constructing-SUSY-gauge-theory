let n=0;function ok(x){if(!x)throw Error("test "+n);n++}
const d=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const c=(p,q)=>[p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]];
const mul=(a,k)=>a.map(x=>x*k),add=(a,b)=>a.map((x,i)=>x+b[i]);
function quat(h){let r=d(h,h);return [25n-r,mul(h,10n),25n+r];}
for(let i=1n;i<=37n;i++)for(let j=1n;j<=37n;j++){
 const [a,p,P]=quat([i%7n-3n,i%5n,j%11n-5n]),[b,q,Q]=quat([j%13n-6n,i%11n-5n,j%7n-3n]);
 for(let k=1n;k<=23n;k++){
  const w=[k%5n-2n,k%13n-6n,(i+j+k)%19n-9n], w2=d(w,w);
  const diff=(a,p)=>add(add(mul(w,2n*d(p,p)),mul(p,-2n*d(p,w))),mul(c(p,w),-2n*a));
  const dp=diff(a,p),dq=diff(b,q);
  ok(d(dp,dp)===4n*P*P*(d(p,p)*w2-d(p,w)**2n));
  ok(d(dq,dq)===4n*Q*Q*(d(q,q)*w2-d(q,w)**2n));
  const aa=d(p,p)*Q*Q,bb=d(q,q)*P*P; const left=(d(p,p)*w2-d(p,w)**2n)*Q*Q+(d(q,q)*w2-d(q,w)**2n)*P*P; ok(left*(aa+bb)>=d(c(p,q),c(p,q))*w2*P*P*Q*Q);
 }
}
for(let h=3n;h<39n;h++)for(let x=-h+1n;x<h;x++)for(let y=-h+1n;y<h;y++){
 const r=h*h-x*x-y*y;if(r<=0n)continue;
 // Gram block on the 2D transverse disk times the angular factor has unit determinant.
 ok(((r+x*x)*(r+y*y)-(x*y)**2n)===r*h*h);
}
return n;