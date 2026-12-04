const q=(a,b=1n)=>[BigInt(a),BigInt(b)],add=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),eq=([a,b],[c,d])=>a*d===b*c,pow=([a,b],t)=>q(a**BigInt(t),b**BigInt(t));
function df(n){let p=1n;for(let k=n;k>0;k-=2)p*=BigInt(k);return p}
function moment(v){if(v.some(x=>x%2))return q(0);return q(v.map(x=>df(x-1)).reduce((x,y)=>x*y),df(v.reduce((x,y)=>x+y)+1))}
let seed=592,n=0;const z=k=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%k;
for(let f=0;f<4096;f++){
 const v=[z(11),z(11),z(11)],d=z(13),i=f%3,w=v.map((x,j)=>x+(j===i?1:0)),k=v.reduce((a,b)=>a+b),h=BigInt(2+z(33)),x=q(h*h-1n,h*h+1n),r=q(2n*h,h*h+1n),rad=q(4n*h*h,(h*h+1n)**2n);
 const sum=v.map((_,i)=>moment(v.map((l,j)=>l+(i===j?2:0)))).reduce(add,q(0));
 if(!eq(sum,moment(v)))throw Error('sphere recurrence');
 const direct=mul(pow(x,d),mul(pow(r,k+1),moment(w)));
 const dip=(!(k%2))?q(0):mul(rad,mul(pow(x,d),mul(pow(rad,(k-1)/2),moment(w))));
 if(!eq(direct,dip))throw Error('dipole division');
 if(k===1){if(!eq(moment(w),v[i]===1?q(1,3):q(0)))throw Error('dipole derivative')}
 n+=2+(k===1?1:0);
}
console.log(n+' exact spherical projection identities passed');
