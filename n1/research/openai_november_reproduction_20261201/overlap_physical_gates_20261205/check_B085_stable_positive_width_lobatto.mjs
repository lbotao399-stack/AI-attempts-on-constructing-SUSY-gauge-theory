// Exact finite-field Lobatto interpolation and alternating total-weight identity.
// The real signs and analytic bound are proved separately via outside-interval evaluation.
const mod=(x,p)=>((x%p)+p)%p;
function pw(x,k,p){let y=1;for(;k;k=Math.floor(k/2)){if(k%2)y=y*x%p;x=x*x%p;}return y;}
function prime(p){if(p<2)return false;for(let k=2;k*k<=p;k++)if(p%k===0)return false;return true;}
let checks=0;
for(let d=1;d<=36;d++)for(let seed=0;seed<7;seed++){
 let p=(Math.ceil((50000+seed*13000)/(2*d)))*(2*d)+1;while(!prime(p))p+=2*d;
 let n=2*d,z=1;const isPrimitive=z=>{if(pw(z,n,p)!==1)return false;for(let e=1;e<n;e++)if(n%e===0&&pw(z,e,p)===1)return false;return true;};
 for(let a=2;!isPrimitive(z);a++)z=pw(a,(p-1)/n,p);
 const inv=x=>{if(mod(x,p)===0)throw Error('nonunit');return pw(mod(x,p),p-2,p);};
 const J=Array.from({length:d+1},(_,j)=>mod((pw(z,j,p)+pw(z,n-j,p))*inv(2),p));
 const t=mod(-(4*d*d+1)*inv(4*d*d-1),p);
 const c=J.map((x,i)=>J.reduce((y,z,j)=>j===i?y:mod(mod(y*mod(t-z,p),p)*inv(x-z),p),1));
 for(let m=0;m<=d;m++){
  const got=c.reduce((a,b,j)=>mod(a+b*pw(J[j],m,p),p),0);
  if(got!==pw(t,m,p))throw Error("degree "+m);checks++;
 }
 let T0=1,T1=t;
 for(let j=2;j<=d;j++)[T0,T1]=[T1,mod(2*t*T1-T0,p)];
 if(c.reduce((a,b,j)=>mod(a+(j%2?-b:b),p),0)!==T1)throw Error("alternation");checks++;
}
console.log('PASS '+checks+' exact interpolation and alternating-weight comparisons');
