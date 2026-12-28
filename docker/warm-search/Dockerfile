ARG BASE_IMAGE=c51-lean-explore-gpu:1.3.0
FROM ${BASE_IMAGE} AS explore
RUN python3 -m venv /opt/proxy && /opt/proxy/bin/pip install --no-cache-dir mcp-proxy==0.15.4

FROM ${BASE_IMAGE} AS loogle
RUN uv venv /opt/proxy && uv pip install --python /opt/proxy/bin/python mcp-proxy==0.15.4
