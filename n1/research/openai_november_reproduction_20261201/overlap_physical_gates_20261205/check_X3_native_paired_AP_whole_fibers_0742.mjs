// Replay exact periodic gauge telescoping and translated AP box counting.
const P=1009, mod=(x,p=P)=>((x%p)+p)%p;
function pow(a,b){let r=1;while(b){if(b&1)r=mod(r*a);a=mod(a*a);b>>=1;}return r;}
const inv=x=>pow(mod(x),P-2);
const mul=([a,b],[c,d])=>[mod(a*c-b*d),mod(a*d+b*c)];
const co=([a,b])=>[a,mod(-b)];
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const S=t=>{let w=inv(1+t*t);return [mod((1-t*t)*w),mod(2*t*w)];};
let count=0;const assert=b=>{if(!b)throw Error('AP replay');count++;};
for(let n=6;n<=78;n+=6){
 const g=Array.from({length:n},(_,i)=>S((i*i+11*i+17)%30));
 const A=S(7);
 for(let t=0;t<n;t++){
   const T=mul(co(g[t]),g[(t+1)%n]);
   assert(eq(mul(mul(g[t],T),co(g[(t+1)%n])),[1,0]));
   assert(eq(mul(mul(g[t],A),co(g[t])),A));
   assert(eq(mul(g[t],co(g[t])),[1,0]));
 }
 for(let den of [2,3,5])for(let off=0;off<den*7;off++){
   for(let r=1;r<=Math.min(17,n*den/2);r++){
     let sp=0,ap=0;
     const cyc=(x,l)=>{let y=mod(x,l);return Math.min(y,l-y)};
     for(let k=0;k<n;k++){
       const da=cyc((2*k+1)*den,2*n*den);
       const ds=cyc(2*k*den+2*off,2*n*den);
       if(da<=2*r)ap++;
       if(ds<=2*r)sp++;
       assert(da>=den);
     }
     const b=Math.floor(2*r/den)+1;
     assert(sp<=b&&ap<=b);
     assert(ap*sp*b*b<=b**4);
   }
 }
}
// Dirac circle normalized mass never reduces the nonnegative accretive cross.
for(let t=0;t<10;t++){
 const [a,b]=S(t);assert(mod(a*a+b*b)===1);
 for(let m=0;m<=15;m++){
   let x=mod((1+a)*inv(2)),y=mod(b*inv(2));
   assert(mod(x*x+y*y)===x);
   assert(mod((m+(1-m)*x)**2+((1-m)*y)**2-(1-m)**2*(x*x+y*y))===mod(m*m+2*m*(1-m)*x));
 }
}
console.log(count+' exact AP offset, Cartan transport and mass checks passed.');
