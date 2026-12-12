import os,resource,subprocess,sys,time
print("$ "+ " ".join(sys.argv[1:]),flush=True)
t=time.monotonic()
rc=subprocess.run(sys.argv[1:]).returncode
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"exit={rc} wall_s={time.monotonic()-t:.3f} user_s={r.ru_utime:.3f} sys_s={r.ru_stime:.3f} darwin_child_maxrss_bytes={r.ru_maxrss}",flush=True)
sys.exit(rc)
